import Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction
import Langlands.Covering.KazhdanPatterson.SpecialPairDuality
import Langlands.Representation.FiniteGeneralLinear.FiniteAdditiveWeights

/-! # Decomposition of locally-`ψ` representations along characters extending `ψ` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uV

section FiniteCommutative

variable {Γ : Type*} [CommGroup Γ] [Finite Γ] {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A representation of a finite commutative group on a complex vector space is spanned by
its joint eigenspaces `⋂_γ ker (w γ - μ γ)`, `μ` running over the characters `Γ →* ℂˣ`.
The vectors come from the Library's character sums `additiveWeightSum`. -/
theorem iSup_iInf_eigenspace_eq_top (w : Representation ℂ Γ V) :
    ⨆ μ : Γ →* ℂˣ, ⨅ γ : Γ, Module.End.eigenspace (w γ) (μ γ : ℂ) = ⊤ := by
  classical
  have := Fintype.ofFinite Γ
  have : IsMulCommutative Γ := ⟨⟨mul_comm⟩⟩
  let ρ : Representation ℂ (Multiplicative (Additive Γ)) V := w
  refine eq_top_iff.mpr fun v _ => ?_
  have hc : (Fintype.card (Additive Γ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv : v = (Fintype.card (Additive Γ) : ℂ)⁻¹ •
      ∑ χ : AddChar (Additive Γ) ℂ, FiniteGeneralLinear.additiveWeightSum ρ χ v := by
    rw [FiniteGeneralLinear.sum_additiveWeightSum, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hv]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun χ _ => ?_)
  refine Submodule.mem_iSup_of_mem (FiniteRep.AbelianNormalBrauer.ofAddChar χ) ?_
  rw [Submodule.mem_iInf]
  intro γ
  rw [Module.End.mem_eigenspace_iff]
  exact FiniteGeneralLinear.apply_additiveWeightSum ρ χ v (Additive.ofMul γ)

end FiniteCommutative

section Powers

variable {k : Type*} [Field k] {V : Type uV} [AddCommGroup V] [Module k V]

/-- If `f` and `g` agree on a `g`-stable subspace `E`, so do all their powers. -/
theorem pow_apply_eq_of_eqOn {f g : Module.End k V} {E : Submodule k V}
    (hE : ∀ u ∈ E, g u ∈ E) (hfg : ∀ u ∈ E, f u = g u) (n : ℕ) :
    ∀ u ∈ E, (f ^ n) u = (g ^ n) u := by
  induction n with
  | zero => intro u _; rfl
  | succ n ih =>
    intro u hu
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hfg u hu,
      ih (g u) (hE u hu)]

end Powers

section Decomposition

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ G V) {L B : Subgroup G} (hLL : L ≤ centralizer (L : Set G))
  (hLB : L ≤ centralizer (B : Set G)) (θ : L →* ℂˣ)

include hLL in
/-- In an abelian subgroup every subgroup is normal. -/
theorem normal_subgroupOf_of_le_centralizer : (B.subgroupOf L).Normal :=
  ⟨fun n hn g => by
    have e : g * n * g⁻¹ = n := by
      rw [show g * n = n * g from Subtype.ext (hLL n.2 g g.2), mul_inv_cancel_right]
    rwa [e]⟩

/-- The commutative group structure on `L ⧸ (B ∩ L)` for an abelian subgroup `L`. -/
abbrev subgroupOfQuotientCommGroup :
    CommGroup (L ⧸ B.subgroupOf L) :=
  have := normal_subgroupOf_of_le_centralizer hLL (B := B)
  { (inferInstance : Group (L ⧸ B.subgroupOf L)) with
    mul_comm := by
      rintro ⟨a⟩ ⟨b⟩
      exact congrArg _ (Subtype.ext (hLL b.2 a a.2) : a * b = b * a) }

include hLL hLB in
/-- Kaplan–Lapid–Zou (2.3b) for an abelian group: let `L` be an abelian subgroup of `G`,
`B` a subgroup centralized by `L` with `B ∩ L` of finite index in `L`, and `θ` a character of
`L`. If the representation `π` is locally-`θ` on `B ∩ L` (with a common exponent), then `V`
is spanned by the parts `V^(θ')` along `L` for the characters `θ'` of `L` that agree with `θ`
on `B ∩ L`. -/
theorem iSup_characterPart_eq_top [(B.subgroupOf L).FiniteIndex]
    (hπ : LocallyCharacterCompatible L B θ (π.comp B.subtype)) :
    ⨆ θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ B → θ' z = θ z},
      characterPart π L.subtype θ'.1 = ⊤ := by
  have hN := normal_subgroupOf_of_le_centralizer hLL (B := B)
  set d := (B.subgroupOf L).index with hd_def
  have hd : d ≠ 0 := FiniteIndex.index_ne_zero
  have hdB : ∀ z : L, (z : G) ^ d ∈ B := fun z => by
    have := (B.subgroupOf L).pow_index_mem z
    rwa [mem_subgroupOf, coe_pow] at this
  have hcomm : ∀ a b : L, Commute a b := fun a b => Subtype.ext (hLL b.2 a a.2)
  set ρ := π.comp B.subtype
  set σ := locallyCharacterAction L B hLL hd hdB θ ρ hπ with hσ_def
  -- `σ l` commutes with every `π l'`.
  have hσπ : ∀ l l' : L, Commute (σ l) (π l') := fun l l' => by
    rw [hσ_def, locallyCharacterAction_apply]
    refine (commute_unipotentRoot d _ ?_).symm.smul_left _
    change Commute (π l') ((θ (l ^ d) : ℂ)⁻¹ • π ((l ^ d : L) : G))
    exact (((hcomm l' (l ^ d)).map L.subtype).map π).smul_right _
  have hσσ : ∀ l l' : L, Commute (σ l) (σ l') := fun l l' => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, (hcomm l l').eq]
  -- On `B ∩ L` the operators `σ` agree with `π`.
  have hσB : ∀ (z : L) (hz : (z : G) ∈ B), σ z = π z := fun z hz =>
    (commutingCompatible_locallyCharacterAction L B hLB hLL hd hdB θ ρ hπ).2 z hz
  -- Every vector is killed by a common power of the operators `σ l - θ l`.
  have hσθ : ∀ u : V, ∃ m : ℕ, ∀ l : L,
      ((σ l - algebraMap ℂ (Module.End ℂ V) (θ l)) ^ m) u = 0 := fun u => by
    obtain ⟨m, hm⟩ := hπ.exists_normalizedAction u
    exact ⟨m, fun l => smul_sub_pow_apply _ (unipotentRoot_sub_one_pow_apply d _ (hm _ (hdB l)))⟩
  -- The quotient action `w l = π l σ(l)⁻¹`, trivial on `B ∩ L`.
  let w : L →* Module.End ℂ V :=
    { toFun := fun l => π l * σ l⁻¹
      map_one' := by rw [inv_one, map_one, coe_one, map_one, one_mul]
      map_mul' := fun a b => by
        change π ((a * b : L) : G) * σ (a * b)⁻¹ = π a * σ a⁻¹ * (π b * σ b⁻¹)
        rw [mul_inv_rev, map_mul σ, coe_mul, map_mul π, mul_assoc (π a) (σ a⁻¹),
          ((hσπ a⁻¹ b).mul_right (hσσ a⁻¹ b⁻¹)).eq]
        simp only [mul_assoc] }
  have hw : ∀ l : L, w l = π l * σ l⁻¹ := fun _ => rfl
  have hker : B.subgroupOf L ≤ w.ker := fun z hz => by
    have hz' : ((z⁻¹ : L) : G) ∈ B := by
      rw [coe_inv]
      exact B.inv_mem (mem_subgroupOf.mp hz)
    rw [MonoidHom.mem_ker, hw, hσB _ hz', ← map_mul, coe_inv, mul_inv_cancel, map_one]
  let := subgroupOfQuotientCommGroup hLL (B := B)
  have : Finite (L ⧸ B.subgroupOf L) := Subgroup.finite_quotient_of_finiteIndex
  let wbar : Representation ℂ (L ⧸ B.subgroupOf L) V := QuotientGroup.lift _ w hker
  have hwbar : ∀ l : L, wbar (l : L ⧸ B.subgroupOf L) = w l := fun _ => rfl
  have hwσ : ∀ (γ : L ⧸ B.subgroupOf L) (l : L), Commute (wbar γ) (σ l) := by
    rintro ⟨l'⟩ l
    change Commute (wbar (l' : L ⧸ B.subgroupOf L)) (σ l)
    rw [hwbar, hw]
    exact ((hσπ l l').symm).mul_left (hσσ l'⁻¹ l)
  have hπw : ∀ l : L, π l = w l * σ l := fun l => by
    rw [hw, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  refine eq_top_iff.mpr ((iSup_iInf_eigenspace_eq_top wbar).symm.le.trans (iSup_le fun μ => ?_))
  let μ' : L →* ℂˣ := μ.comp (QuotientGroup.mk' (B.subgroupOf L))
  have hμ' : ∀ z : L, (z : G) ∈ B → θ z * μ' z = θ z := fun z hz => by
    have : (z : L ⧸ B.subgroupOf L) = 1 := (QuotientGroup.eq_one_iff z).mpr (mem_subgroupOf.mpr hz)
    change θ z * μ (z : L ⧸ B.subgroupOf L) = θ z
    rw [this, map_one, mul_one]
  refine le_trans ?_ (le_iSup (fun θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ B → θ' z = θ z} =>
    characterPart π L.subtype θ'.1) ⟨θ * μ', hμ'⟩)
  set E := ⨅ γ : L ⧸ B.subgroupOf L, Module.End.eigenspace (wbar γ) (μ γ : ℂ) with hE_def
  have hmemE : ∀ u : V, u ∈ E ↔ ∀ γ, wbar γ u = (μ γ : ℂ) • u := fun u => by
    rw [hE_def, Submodule.mem_iInf]
    simp only [Module.End.mem_eigenspace_iff]
  have hEσ : ∀ l : L, ∀ u ∈ E, σ l u ∈ E := fun l u hu => by
    rw [hmemE] at hu ⊢
    intro γ
    rw [← Module.End.mul_apply, (hwσ γ l).eq, Module.End.mul_apply, hu γ, map_smul]
  intro u hu
  obtain ⟨m, hm⟩ := hσθ u
  refine (mem_characterPart π L.subtype _).mpr ⟨m, fun l => ?_⟩
  set c := algebraMap ℂ (Module.End ℂ V) ((θ * μ') l : ℂ)
  set Y := ((μ' l : ℂ) • σ l : Module.End ℂ V)
  have hYE : ∀ v ∈ E, (Y - c) v ∈ E := fun v hv => by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.algebraMap_end_apply]
    exact E.sub_mem (E.smul_mem _ (hEσ l v hv)) (E.smul_mem _ hv)
  have hXY : ∀ v ∈ E, (π (L.subtype l) - c) v = (Y - c) v := fun v hv => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, Subgroup.coe_subtype, hπw,
      Module.End.mul_apply, ← hwbar, (hmemE _).mp (hEσ l v hv)]
    rfl
  rw [pow_apply_eq_of_eqOn hYE hXY m u hu]
  have e : Y - c = (μ' l : ℂ) • (σ l - algebraMap ℂ (Module.End ℂ V) (θ l)) := by
    rw [smul_sub]
    change (μ' l : ℂ) • σ l - algebraMap ℂ (Module.End ℂ V) ((θ * μ') l : ℂ) = _
    congr 1
    rw [MonoidHom.mul_apply, Units.val_mul, mul_comm (θ l : ℂ), map_mul, ← Algebra.smul_def]
  rw [e, smul_pow, LinearMap.smul_apply, hm l, smul_zero]

end Decomposition

section CenterPart

variable {G : Type uG} [Group G] {M : Subgroup G} (χ : M →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)

/-- The part along `M` of a character `ψ` that agrees with `χ` on `M ∩ Z(G)` lies in the part
along `M ∩ Z(G)` of the restriction of `χ`. -/
theorem characterPart_le_characterPart_center (ψ : M →* ℂˣ)
    (hψ : ∀ n : M, (n : G) ∈ center G → ψ n = χ n) :
    characterPart π M.subtype ψ ≤
      characterPart π (M ⊓ center G).subtype (χ.comp (Subgroup.inclusion inf_le_left)) := by
  intro v hv
  obtain ⟨m, hm⟩ := (mem_characterPart π M.subtype ψ).mp hv
  refine (mem_characterPart π _ _).mpr ⟨m, fun z => ?_⟩
  have := hm (Subgroup.inclusion inf_le_left z)
  rwa [hψ _ z.2.2] at this

end CenterPart

namespace IsSpecialPair

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  (hAc : A ≤ center G) {M : Subgroup G} (hMN : M ≤ N) (hAM : A ≤ M) [M.Normal]
  (χ : M →* ℂˣ) (hχ : Function.Injective (χ.comp (Subgroup.inclusion hAM)))
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)

omit [M.Normal] in
include h hMN hAM in
/-- A subgroup `M` with `A ≤ M ≤ N` is normal in `G`: its commutators with `G` lie in `A`. -/
theorem normal_of_le : M.Normal :=
  normal_of_commutator_mem_le (h.commutator_mem_of_le hMN) hAM

include h hAc hMN hχ in
/-- Kaplan–Lapid–Zou (3.10): let `(H, N)` be a special pair in `G` for a finite cyclic central
`A`, let `A ≤ M ≤ N` with `M` normal, and let `χ` be a character of `M` faithful on `A`. A
representation of `G` is locally-`χ` (spanned by the translates of `V^(χ)`) exactly when it is
locally-`ψ` for the restriction `ψ` of `χ` to `Z_M(G) = M ∩ Z(G)`. -/
theorem isLocallyCharacterOrbit_iff [IsCyclic A] [Finite A] :
    IsLocallyCharacterOrbit π χ ↔
      IsLocallyCharacter π (M ⊓ center G).subtype (χ.comp (Subgroup.inclusion inf_le_left)) := by
  rw [isLocallyCharacter_iff_characterPart_eq_top]
  constructor
  · intro hπ
    refine eq_top_iff.mpr (hπ.symm.le.trans (iSup_le fun g => ?_))
    refine (map_characterPart_le π χ g).trans ?_
    refine characterPart_le_characterPart_center χ π _ fun n hn => ?_
    exact conjCharacter_apply_of_mem_center χ g⁻¹ n hn
  · intro hπ
    have hLL := h.le_centralizer_of_injective hMN hAM χ hχ
    have hLB : M ≤ centralizer ((center G : Subgroup G) : Set G) := fun x _ c hc =>
      (Subgroup.mem_center_iff.mp hc x).symm
    have := h.finiteIndex_centralizer hMN
    have := finiteIndex_center_subgroupOf hAc (h.commutator_mem_of_le hMN) (M := M)
    have hcompat : LocallyCharacterCompatible M (center G) χ (π.comp (center G).subtype) :=
      fun v => by
        have hv : v ∈ characterPart π (M ⊓ center G).subtype
            (χ.comp (Subgroup.inclusion inf_le_left)) := hπ ▸ Submodule.mem_top
        obtain ⟨m, hm⟩ := (mem_characterPart π _ _).mp hv
        exact ⟨m, fun z hz => hm ⟨z, z.2, hz⟩⟩
    refine eq_top_iff.mpr ((iSup_characterPart_eq_top π hLL hLB χ hcompat).symm.le.trans
      (iSup_le fun θ' => ?_))
    obtain ⟨g, hg⟩ := (h.exists_conjCharacter_eq_iff hAc hMN hAM χ hχ θ'.1).mpr
      fun n hn => θ'.2 n hn
    intro v hv
    rw [← hg] at hv
    have hgv := apply_mem_characterPart_conj π (conjCharacter χ g) g hv
    rw [conjCharacter_conjCharacter, mul_inv_cancel] at hgv
    have e1 : conjCharacter χ 1 = χ := MonoidHom.ext fun y => by
      rw [conjCharacter_apply, map_one, MulAut.one_apply]
    rw [e1] at hgv
    refine Submodule.mem_iSup_of_mem g⁻¹ ⟨π g v, hgv, ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end IsSpecialPair

end Langlands.KazhdanPatterson
