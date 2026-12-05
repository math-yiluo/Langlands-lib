import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductFactorsProof
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupport
import Langlands.Covering.KazhdanPatterson.KPDeterminantPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.KPMergedBlockInclusion
import Langlands.Covering.KazhdanPatterson.RefinedBlockPowerTensor
import Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof

/-! # Weak classes of the factors of a conjugated metaplectic tensor product

Let `ρ = (α₁ ⊗ ⋯ ⊗ αₖ)_ω` be a metaplectic tensor product on the covered Levi of a block shape
`C`, and let `g` be an element of the cover lifting a permutation matrix that conjugates the
Levi of `C` onto the Levi of a block shape `C'`. If the conjugate `ᵍρ` is a metaplectic tensor
product `(β₁ ⊗ ⋯ ⊗ βₗ)_ω'`, then the factor of `β` in the image of block `k` is weakly
equivalent to `αₖ`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)
open Representation (IntertwiningMap)
open scoped DirectSum MonoidAlgebra

attribute [local instance] trivialCoefficientAction

universe u uG uM uV

namespace WeylFactorClasses

/-- Let `X` be a semisimple module whose module maps to `Y` have ranges spanning `Y`. Then a
nonzero module map `X' → Y` gives a nonzero module map `X' → X`. -/
theorem nonzero_map_of_spanning_ranges
    {R X X' Y : Type*} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
    [AddCommGroup Y] [Module R Y] [IsSemisimpleModule R X]
    (hspan : (⨆ f : X →ₗ[R] Y, LinearMap.range f) = ⊤)
    (f' : X' →ₗ[R] Y) (hf' : f' ≠ 0) :
    ∃ t : X' →ₗ[R] X, t ≠ 0 := by
  classical
  let I := X →ₗ[R] Y
  let q : (⨁ _ : I, X) →ₗ[R] Y := DirectSum.toModule R I Y (fun f => f)
  have hq : Function.Surjective q := LinearMap.range_eq_top.mp (top_unique (by
    rw [← hspan]
    apply iSup_le
    intro f
    rintro y ⟨x, rfl⟩
    exact ⟨DirectSum.lof R I (fun _ => X) f x, by simp [q]⟩))
  let : IsSemisimpleModule R (⨁ _ : I, X) :=
    inferInstanceAs (IsSemisimpleModule R (DFinsupp (fun _ : I => X)))
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property q hq f'
  have hs0 : s ≠ 0 := by
    intro h
    apply hf'
    rw [← hs, h, LinearMap.comp_zero]
  obtain ⟨x, hx⟩ : ∃ x, s x ≠ 0 := by
    by_contra! h
    exact hs0 (LinearMap.ext h)
  obtain ⟨i, hi⟩ : ∃ i : I, s x i ≠ 0 := by
    by_contra! h
    exact hx (DFinsupp.ext h)
  refine ⟨(DirectSum.component R I (fun _ => X) i).comp s, ?_⟩
  intro h
  exact hi (LinearMap.congr_fun h x)

set_option maxHeartbeats 1000000 in
/-- Let `N` be a normal subgroup of finite index of `G`, and `j : G → M` a homomorphism such
that conjugation by every element of `M` acts on `j(N)` through conjugation by an element of
`G`. Let `ρ` and `τ` be irreducible. If `ρ` and `ρ'` both have nonzero `N`-intertwiners to `τ`
read through `j`, then `ρ'` has a nonzero `N`-intertwiner to `ρ`. -/
theorem nonzero_restrictionIntertwiner_of_conjugation
    {G : Type uG} [Group G] {M : Type uM} [Group M]
    {V V' W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W] (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (j : G →* M)
    (hconj : ∀ x : M, ∃ b : G, ∀ y : N, x * j y = j (b * y * b⁻¹) * x)
    (ρ : Representation ℂ G V) (ρ' : Representation ℂ G V') (τ : Representation ℂ M W)
    (hirr : ρ.IsIrreducible) (hτ : τ.IsIrreducible)
    (f : IntertwiningMap (ρ.comp N.subtype) (τ.comp (j.comp N.subtype))) (hf : f ≠ 0)
    (f' : IntertwiningMap (ρ'.comp N.subtype) (τ.comp (j.comp N.subtype))) (hf' : f' ≠ 0) :
    ∃ t : IntertwiningMap (ρ'.comp N.subtype) (ρ.comp N.subtype), t ≠ 0 := by
  let ρN := ρ.comp N.subtype
  let ρ'N := ρ'.comp N.subtype
  let τN := τ.comp (j.comp N.subtype)
  let X := Representation.asModule ρN
  let Y := Representation.asModule τN
  let S : Submodule ℂ[N] Y := ⨆ p : X →ₗ[ℂ[N]] Y, LinearMap.range p
  let : IsSemisimpleModule ℂ[N] X := FiniteIndexRestriction.isSemisimpleModule_asModule ρ N hirr
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (IntertwiningMap.ext (LinearMap.ext h))
  have horbit (x : M) : (Representation.asModuleEquiv τN).symm (τ x (f v)) ∈ S := by
    obtain ⟨b, hb⟩ := hconj x⁻¹
    let t : IntertwiningMap ρN τN :=
      { toLinearMap := (τ x).comp (f.toLinearMap.comp (ρ b))
        isIntertwining' := fun y => by
          apply LinearMap.ext
          intro w
          have hby : b * (y : G) * b⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance _ y.property b
          have ht := f.isIntertwining _ _ (⟨b * y * b⁻¹, hby⟩ : N) (ρ b w)
          change f (ρ (b * y * b⁻¹) (ρ b w)) =
            τ (j (b * y * b⁻¹)) (f (ρ b w)) at ht
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply] at ht
          have he : j y * x = x * j (b * y * b⁻¹) := by
            calc
              j y * x = x * (x⁻¹ * j y) * x := by group
              _ = x * j (b * y * b⁻¹) := by rw [hb y]; group
          change τ x (f (ρ b (ρ y w))) = τ (j y) (τ x (f (ρ b w)))
          rw [ht, ← Module.End.mul_apply, ← map_mul, ← he, map_mul, Module.End.mul_apply] }
    let p : X →ₗ[ℂ[N]] Y := IntertwiningMap.equivLinearMapAsModule _ _ t
    apply Submodule.mem_iSup_of_mem p
    refine ⟨(Representation.asModuleEquiv ρN).symm (ρ b⁻¹ v), ?_⟩
    change τ x (f (ρ b (ρ b⁻¹ v))) = τ x (f v)
    rw [Representation.self_inv_apply]
  have hmemS (w : W) : (Representation.asModuleEquiv τN).symm w ∈ S := by
    have hmem : w ∈ Submodule.span ℂ (Set.range fun x => τ x (f v)) := by
      rw [FiniteIndexRestriction.span_orbit_eq_top τ hτ hv]
      exact Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨x, rfl⟩ := hy
      exact horbit x
    | zero => rw [map_zero]; exact Submodule.zero_mem S
    | add _ _ _ _ hy hz => rw [map_add]; exact Submodule.add_mem S hy hz
    | smul a _ _ hy =>
      rw [Representation.asModuleEquiv_symm_map_smul]
      exact Submodule.smul_mem S (algebraMap ℂ ℂ[N] a) hy
  have hspan : S = ⊤ := top_unique fun w _ => hmemS (Representation.asModuleEquiv τN w)
  let e := IntertwiningMap.equivLinearMapAsModule ρ'N τN
  have hf'₀ : e f' ≠ 0 := fun h => hf' (e.injective (h.trans e.map_zero.symm))
  obtain ⟨l, hl⟩ := nonzero_map_of_spanning_ranges hspan (e f') hf'₀
  let E := IntertwiningMap.equivLinearMapAsModule ρ'N ρN
  exact ⟨E.symm l, fun h => hl (E.symm.injective (h.trans E.symm.map_zero.symm))⟩

end WeylFactorClasses

section Linear

open CuspidalSupport

variable {F : Type*} [Field F] {r : ℕ} {C C' : BlockShape r} {w : Equiv.Perm (Fin r)}

/-- Inverse conjugation by the permutation matrix of `w` carries the image of block
`blockMap C C' w k` of `C'` onto the image of block `k` of `C`, through `factorHom`. -/
theorem permutation_inv_conj_leviBlockInclusion (hw : ConjugatesLevi (F := F) C C' w)
    (k : Fin C.length) (x : GeneralLinear (C'.size (blockMap C C' w k)) F) :
    (GeneralLinear.permutation r F w)⁻¹ *
        C'.leviEmbedding F (leviBlockInclusion C' (blockMap C C' w k) x) *
        GeneralLinear.permutation r F w =
      C.leviEmbedding F (leviBlockInclusion C k (factorHom hw k x)) := by
  rw [← leviConjugation_symm_embedding C C' w hw]
  congr 1
  funext i
  by_cases hi : i = k
  · subst hi
    change _ = Pi.mulSingle (M := fun j => GeneralLinear (C.size j) F) i (factorHom hw i x) i
    rw [Pi.mulSingle_eq_same]
    rfl
  · change _ = Pi.mulSingle (M := fun j => GeneralLinear (C.size j) F) k (factorHom hw k x) i
    rw [Pi.mulSingle_eq_of_ne hi]
    exact leviConjugation_symm_mulSingle_ne hw hi x

/-- The block permutation `π` of `Fin (C.size k)` obtained from the bijection of block `k` of
`C` with its target block and the identification of the two sizes. -/
def blockSelfPerm (hw : ConjugatesLevi (F := F) C C' w) (k : Fin C.length)
    (h : C.size k = C'.size (blockMap C C' w k)) : Equiv.Perm (Fin (C.size k)) :=
  (blockPositionEquiv hw k).trans (finCongr h).symm

/-- After the identification of the block sizes, `factorHom` is conjugation by a permutation
matrix. -/
theorem factorHom_reindex (hw : ConjugatesLevi (F := F) C C' w) (k : Fin C.length)
    (h : C.size k = C'.size (blockMap C C' w k)) (x : GeneralLinear (C.size k) F) :
    factorHom hw k (GeneralLinear.reindex (finCongr h) x) =
      GeneralLinear.permutation (C.size k) F (blockSelfPerm hw k h).symm * x *
        (GeneralLinear.permutation (C.size k) F (blockSelfPerm hw k h).symm)⁻¹ := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [factorHom_apply_entry, GeneralLinear.permutation_conjugate_entry]
  rfl

/-- A conjugating permutation preserves the sizes of corresponding blocks. -/
theorem size_blockMap (hw : ConjugatesLevi (F := F) C C' w) (k : Fin C.length) :
    C.size k = C'.size (blockMap C C' w k) := by
  simpa using Fintype.card_congr (blockPositionEquiv hw k)

end Linear

section Cast

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- The identification of the covers of `GL_s(F)` and `GL_{s'}(F)` in the family along an
equality `s = s'`. -/
def kpCoverCongr {s s' : ℕ} (h : s = s') : (𝒢 s).Extension ≃* (𝒢 s').Extension := by
  subst h
  exact MulEquiv.refl _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpCoverCongr_refl {s : ℕ} (x : (𝒢 s).Extension) : kpCoverCongr K H c rfl x = x :=
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpCoverCongr {s s' : ℕ} (h : s = s') (x : (𝒢 s).Extension) :
    projection (𝒢 s') (kpCoverCongr K H c h x) =
      GeneralLinear.reindex (finCongr h) (projection (𝒢 s) x) := by
  subst h
  ext i j
  simp [GeneralLinear.reindex]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpCoverCongr_inl {s s' : ℕ} (h : s = s') (a : rootsOfUnity n F) :
    kpCoverCongr K H c h (inl (𝒢 s) a) = inl (𝒢 s') a := by
  subst h
  rfl

/-- Two irreducible genuine representations `α` and `β` of covers in the family of equal ranks
are weakly equivalent when both map nontrivially, on determinant-power preimages, into one
irreducible representation `τ`, through homomorphisms `j` and `j'` that agree up to the
identification of the covers and an inner automorphism of the cover. -/
theorem kpWeakClassOf_eq_of_blockIntertwiners {s s' : ℕ} (h : s = s') (hs : 0 < s)
    {M : Type u} [Group M] {W : Type u} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ M W) (hτ : τ.IsIrreducible)
    (α : KPFamilyRep K H c ε D s) (β : KPFamilyRep K H c ε D s')
    (hα : letI := (D s).topology; α.obj.IsIrreducible)
    (hβ : letI := (D s').topology; β.obj.IsIrreducible)
    (j : (𝒢 s).Extension →* M)
    (hconj : ∀ x : M, ∃ b : (𝒢 s).Extension,
      ∀ y : determinantPowerPreimage (𝒢 s) n, x * j y = j (b * y * b⁻¹) * x)
    (j' : (𝒢 s').Extension →* M)
    (f : letI := (D s).topology
      IntertwiningMap (α.obj.representation.comp (determinantPowerPreimage (𝒢 s) n).subtype)
        (τ.comp (j.comp (determinantPowerPreimage (𝒢 s) n).subtype)))
    (hf : f ≠ 0)
    (f' : letI := (D s').topology
      IntertwiningMap (β.obj.representation.comp (determinantPowerPreimage (𝒢 s') n).subtype)
        (τ.comp (j'.comp (determinantPowerPreimage (𝒢 s') n).subtype)))
    (hf' : f' ≠ 0) (b : (𝒢 s).Extension)
    (hjj' : ∀ y ∈ determinantPowerPreimage (𝒢 s) n,
      j' (kpCoverCongr K H c h y) = j (b * y * b⁻¹)) :
    kpWeakClassOf hn K H c D ε α hα = kpWeakClassOf hn K H c D ε β hβ := by
  subst h
  let : TopologicalSpace (𝒢 s).Extension := (D s).topology
  let N := determinantPowerPreimage (𝒢 s) n
  let : N.Normal := inferInstanceAs (((determinantPowerSubgroup n s F).comap
    (projection (𝒢 s))).Normal)
  let : (determinantPowerSubgroup n s F).FiniteIndex :=
    determinantPowerSubgroup_finiteIndex n hn s
  let : N.FiniteIndex := inferInstanceAs (((determinantPowerSubgroup n s F).comap
    (projection (𝒢 s))).FiniteIndex)
  let βr := β.obj.representation
  let β' := βr.comp (MulAut.conj b⁻¹).toMonoidHom
  have : βr.IsIrreducible := hβ
  have hβ' : Representation.IsIrreducible β' :=
    CuspidalSupport.isIrreducible_comp_of_surjective βr (MulAut.conj b⁻¹).toMonoidHom
      (MulAut.conj b⁻¹).surjective
  have hmem (z : N) : b⁻¹ * (z : (𝒢 s).Extension) * b⁻¹⁻¹ ∈ N :=
    Subgroup.Normal.conj_mem inferInstance _ z.property b⁻¹
  let f'' : IntertwiningMap (β'.comp N.subtype) (τ.comp (j.comp N.subtype)) :=
    { toLinearMap := f'.toLinearMap
      isIntertwining' := fun z => by
        apply LinearMap.ext
        intro v
        have hz := f'.isIntertwining _ _ (⟨_, hmem z⟩ : N) v
        have hj := hjj' _ (hmem z)
        rw [kpCoverCongr_refl] at hj
        change f' (βr (b⁻¹ * z * b⁻¹⁻¹) v) = τ (j' (b⁻¹ * z * b⁻¹⁻¹)) (f' v) at hz
        change f' (βr (b⁻¹ * z * b⁻¹⁻¹) v) = τ (j z) (f' v)
        rw [hz, hj]
        congr 3
        group }
  have hf'' : f'' ≠ 0 := by
    intro h0
    apply hf'
    ext v
    exact LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h0) v
  obtain ⟨t, ht⟩ := WeylFactorClasses.nonzero_restrictionIntertwiner_of_conjugation N j hconj
    α.obj.representation β' τ hα hτ f hf f'' hf''
  let L : IntertwiningMap (βr.comp N.subtype) (β'.comp N.subtype) :=
    { toLinearMap := βr b⁻¹
      isIntertwining' := fun z => by
        apply LinearMap.ext
        intro v
        change βr b⁻¹ (βr z v) = βr (b⁻¹ * z * b⁻¹⁻¹) (βr b⁻¹ v)
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
        congr 2
        group }
  let t' := t.comp L
  have ht' : t' ≠ 0 := by
    intro h0
    apply ht
    ext v
    have h1 := LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h0) (βr b v)
    change t (βr b⁻¹ (βr b v)) = 0 at h1
    have hv : βr b⁻¹ (βr b v) = v := Representation.inv_self_apply βr b v
    exact hv ▸ h1
  have hweak := isKPWeaklyEquivalent_of_powerRestrictionIntertwining hn (inl (𝒢 s))
    (projection (𝒢 s)) (D s).continuous_projection (projection_inl (𝒢 s)) ε α β hs
    (projection_surjective (𝒢 s)) hα hβ t' ht'
  exact congrArg (Sigma.mk s) (Quotient.sound hweak)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inclusion of a block cover into the covered Levi is the identity on coefficients. -/
theorem coe_coveredLeviBlockInclusion_inl {r : ℕ} (B : BlockShape r)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id _) (B.leviEmbedding F)) (i : Fin B.length) (a : rootsOfUnity n F) :
    (coveredLeviBlockInclusion B σ κ H c m i (inl (twistedBlockCocycle B κ H c i) a) :
      σ.Extension) = inl σ a := by
  change m.toMonoidHom (twistedBlockInclusion B κ H c i (inl _ a)) = _
  have h : twistedBlockInclusion B κ H c i (inl _ a) = inl (blockLeviCocycle B κ H c) a := by
    apply NormalizedTwoCocycle.Extension.ext
    · rfl
    · exact map_one (leviBlockInclusion B i)
  rw [h]
  exact m.toMonoidHom_inl a

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Let `X = (α₁ ⊗ ⋯ ⊗ αₖ)_ω` and `X' = (β₁ ⊗ ⋯ ⊗ βₗ)_ω'` be metaplectic tensor products on the
covered Levis of block shapes `C` and `C'`, and let `g` lift the permutation matrix of a
permutation `w` conjugating the Levi of `C` onto the Levi of `C'`. If the conjugate `ᵍX` is
isomorphic to `X'`, then for every block `k` of `C` the factor `αₖ` is weakly equivalent to the
factor of `β` at the image block `blockMap C C' w k`. -/
theorem kpWeakClassOf_eq_of_conjugate {r : ℕ} (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (C C' : BlockShape r)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun k => K (C.size k)) H c)
      (𝒢 r) (MonoidHom.id _) (C.leviEmbedding F))
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle C' (fun k => K (C'.size k)) H c)
      (𝒢 r) (MonoidHom.id _) (C'.leviEmbedding F))
    (hC : 0 < C.length) (hC' : 0 < C'.length)
    {w : Equiv.Perm (Fin r)} (hw : CuspidalSupport.ConjugatesLevi (F := F) C C' w)
    (g : (𝒢 r).Extension) (hgP : projection (𝒢 r) g = GeneralLinear.permutation r F w)
    (hg : ∀ x : (𝒢 r).Extension,
      x ∈ leviPreimage C' (𝒢 r) ↔ g⁻¹ * x * g ∈ leviPreimage C (𝒢 r))
    (α : ∀ k : Fin C.length, KPFamilyRep K H c ε D (C.size k))
    (β : ∀ k : Fin C'.length, KPFamilyRep K H c ε D (C'.size k))
    (hα : ∀ k, letI := (D (C.size k)).topology; (α k).obj.IsIrreducible)
    (hβ : ∀ k, letI := (D (C'.size k)).topology; (β k).obj.IsIrreducible)
    (ω ω' : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε C)
    (X' : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε C')
    (hX : IsGenuineMetaplecticTensorProduct C n (𝒢 r) hn (D r) ε (fun k => K (C.size k)) H c m
      hA (fun k => D (C.size k)) hC α ω X)
    (hX' : IsGenuineMetaplecticTensorProduct C' n (𝒢 r) hn (D r) ε (fun k => K (C'.size k)) H c
      m' hA (fun k => D (C'.size k)) hC' β ω' X')
    (e : letI := (D r).topology
      (Aubert.General.conjugationFunctor g hg).obj X.obj ≅ X'.obj)
    (k : Fin C.length) :
    kpWeakClassOf hn K H c D ε (α k) (hα k) =
      kpWeakClassOf hn K H c D ε (β (CuspidalSupport.blockMap C C' w k)) (hβ _) := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let k' := CuspidalSupport.blockMap C C' w k
  have h : C.size k = C'.size k' := size_blockMap hw k
  let ι : (𝒢 (C.size k)).Extension →* leviPreimage C (𝒢 r) :=
    coveredLeviBlockInclusion C (𝒢 r) (fun k => K (C.size k)) H c m k
  let ι' : (𝒢 (C'.size k')).Extension →* leviPreimage C' (𝒢 r) :=
    coveredLeviBlockInclusion C' (𝒢 r) (fun k => K (C'.size k)) H c m' k'
  let conj : leviPreimage C' (𝒢 r) →* leviPreimage C (𝒢 r) :=
    (Aubert.General.conjugationEquiv g hg).toMonoidHom
  let j' : (𝒢 (C'.size k')).Extension →* leviPreimage C (𝒢 r) := conj.comp ι'
  obtain ⟨f₀, hf₀⟩ := IsGenuineMetaplecticTensorProduct.exists_blockIntertwiner C n (𝒢 r) hn
    (D r) ε (fun k => K (C.size k)) H c m hA (fun k => D (C.size k)) hC hX k
  obtain ⟨f'₀, hf'₀⟩ := IsGenuineMetaplecticTensorProduct.exists_blockIntertwiner C' n (𝒢 r) hn
    (D r) ε (fun k => K (C'.size k)) H c m' hA (fun k => D (C'.size k)) hC' hX' k'
  let N' := determinantPowerPreimage (𝒢 (C'.size k')) n
  let : TopologicalSpace (𝒢 (C'.size k')).Extension := (D (C'.size k')).topology
  let E := SmoothRep.hom e.inv
  let f' : IntertwiningMap ((β k').obj.representation.comp N'.subtype)
      (X.obj.representation.comp (j'.comp N'.subtype)) :=
    { toLinearMap := E.toLinearMap.comp f'₀.toLinearMap
      isIntertwining' := fun z => by
        apply LinearMap.ext
        intro v
        have h1 := f'₀.isIntertwining _ _ z v
        have h2 := E.isIntertwining _ _ (ι' z) (f'₀ v)
        change E (f'₀ ((β k').obj.representation z v)) =
          X.obj.representation (j' z) (E (f'₀ v))
        exact (congrArg E h1).trans h2 }
  have hf' : f' ≠ 0 := by
    intro h0
    apply hf'₀
    ext v
    have h1 := LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h0) v
    have h2 := congrArg (fun φ => SmoothRep.hom φ (f'₀ v)) e.inv_hom_id
    change SmoothRep.hom e.hom (E (f'₀ v)) = f'₀ v at h2
    change E (f'₀ v) = 0 at h1
    rw [h1, map_zero] at h2
    exact h2.symm
  have hconj : ∀ x : leviPreimage C (𝒢 r), ∃ b : (𝒢 (C.size k)).Extension,
      ∀ y : determinantPowerPreimage (𝒢 (C.size k)) n, x * ι y = ι (b * y * b⁻¹) * x := by
    intro x
    obtain ⟨b, _, hb⟩ :=
      exists_conjugate_coveredLeviBlockInclusion C (𝒢 r) (fun k => K (C.size k)) H c m n hA k x
    exact ⟨b, hb⟩
  obtain ⟨b, hb⟩ := projection_surjective (𝒢 (C.size k))
    (GeneralLinear.permutation (C.size k) F (blockSelfPerm hw k h).symm)
  have hjj' : ∀ y ∈ determinantPowerPreimage (𝒢 (C.size k)) n,
      j' (kpCoverCongr K H c h y) = ι (b * y * b⁻¹) := by
    intro y hy
    apply Subtype.ext
    let f₁ : (𝒢 (C.size k)).Extension →* (𝒢 r).Extension :=
      (leviPreimage C (𝒢 r)).subtype.comp (j'.comp (kpCoverCongr K H c h).toMonoidHom)
    let f₂ : (𝒢 (C.size k)).Extension →* (𝒢 r).Extension :=
      (leviPreimage C (𝒢 r)).subtype.comp (ι.comp (MulAut.conj b).toMonoidHom)
    refine coverHom_eq_on_determinantPowerPreimage (C.positive k) hn hA (𝒢 (C.size k)) (𝒢 r)
      f₁ f₂ ?_ ?_ hy
    · intro x
      change projection (𝒢 r) (g⁻¹ * (ι' (kpCoverCongr K H c h x) : (𝒢 r).Extension) * g) =
        projection (𝒢 r) (ι (b * x * b⁻¹) : (𝒢 r).Extension)
      rw [map_mul, map_mul, map_inv, hgP]
      change (GeneralLinear.permutation r F w)⁻¹ * C'.leviEmbedding F (leviBlockInclusion C' k'
          (projection (𝒢 (C'.size k')) (kpCoverCongr K H c h x))) *
            GeneralLinear.permutation r F w =
        C.leviEmbedding F (leviBlockInclusion C k (projection (𝒢 (C.size k)) (b * x * b⁻¹)))
      have hp : projection (𝒢 (C.size k)) (b * x * b⁻¹) =
          GeneralLinear.permutation (C.size k) F (blockSelfPerm hw k h).symm *
            projection (𝒢 (C.size k)) x *
              (GeneralLinear.permutation (C.size k) F (blockSelfPerm hw k h).symm)⁻¹ := by
        rw [map_mul, map_mul, map_inv, hb]
      rw [projection_kpCoverCongr, permutation_inv_conj_leviBlockInclusion hw k,
        factorHom_reindex hw k h, hp]
    · intro a
      have hc1 : (ι' (inl (𝒢 (C'.size k')) a) : (𝒢 r).Extension) = inl (𝒢 r) a :=
        coe_coveredLeviBlockInclusion_inl H c C' (𝒢 r) (fun k => K (C'.size k)) m' k' a
      have hc2 : (ι (inl (𝒢 (C.size k)) a) : (𝒢 r).Extension) = inl (𝒢 r) a :=
        coe_coveredLeviBlockInclusion_inl H c C (𝒢 r) (fun k => K (C.size k)) m k a
      have hb' : b * inl (𝒢 (C.size k)) a * b⁻¹ = inl _ a := by
        rw [Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center _ a) b,
          mul_inv_cancel_right]
      have hg' : g⁻¹ * inl (𝒢 r) a * g = inl (𝒢 r) a := by
        rw [Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center _ a) g⁻¹,
          inv_mul_cancel_right]
      change g⁻¹ * (ι' (kpCoverCongr K H c h (inl _ a)) : (𝒢 r).Extension) * g =
        (ι (b * inl _ a * b⁻¹) : (𝒢 r).Extension)
      rw [kpCoverCongr_inl, hb', hc1, hc2, hg']
  exact kpWeakClassOf_eq_of_blockIntertwiners hn K H c D ε h (C.positive k) X.obj.representation
    hX.1 (α k) (β k') (hα k) (hβ k') ι hconj j' f₀ hf₀ f' hf' b hjj'

end Cast

end Langlands.KazhdanPatterson
