import Langlands.BushnellKutzko.PositiveDepthTypeHeckeInjectivityStatement
import Langlands.BushnellKutzko.PositiveDepthTypeHeckeInvertibilityStatement

/-! # Hecke injectivity for simple types of kind (a), from invertibility of the Hecke kernels -/

open ValuativeRel

noncomputable section

namespace Langlands.BushnellKutzko

open Langlands.Hecke.CosetKernel

universe uG uW uV uF uρ uπ

section Generic

variable {G : Type uG} [Group G] {J : Subgroup G} {W : Type uW} {V : Type uV}
  [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ J W} {π : Representation ℂ G V} {x : G} {T : W →ₗ[ℂ] W}
  {Φ : W →ₗ[ℂ] V}

/-- The orbit of the coset `yJ` under left multiplication by `J` is the set of cosets `a y J`,
`a ∈ J`. -/
theorem orbit_mk_eq_range (y : G) :
    MulAction.orbit J (QuotientGroup.mk y : G ⧸ J) =
      Set.range fun a : J => (QuotientGroup.mk ((a : G) * y) : G ⧸ J) :=
  rfl

/-- An element of `I_x(ρ)` intertwines `ρ^x` with `ρ` in the sense of `IsIntertwinerAt`. -/
theorem isIntertwinerAt_of_intertwiningSpace (Θ : intertwiningSpace ρ ρ x) :
    IsIntertwinerAt ρ x Θ.toLinearMap := by
  intro h h' hh' w
  have hd : (h : G) ∈ intertwiningDomain J J x :=
    mem_intertwiningDomain.mpr ⟨hh' ▸ h'.2, h.2⟩
  have key := Representation.IntertwiningMap.isIntertwining _ _ Θ
    (⟨h, hd⟩ : intertwiningDomain J J x) w
  have hconj : intertwiningDomainConj J J x ⟨h, hd⟩ = h' := Subtype.ext (by simp [hh'])
  have hincl : intertwiningDomainIncl J J x ⟨h, hd⟩ = h := Subtype.ext (by simp)
  simpa [hconj, hincl] using key

/-- **The Hecke kernel on one double coset acts by a multiple of the Hecke mean.** For `T`
intertwining `ρ^x` with `ρ`, a `J`-intertwiner `Φ` and finitely many cosets `a x J`, the action
of `cosetKernel ρ x T` on `Φ` is the number of cosets `a x J` (`a ∈ J`) times
`typeHeckeMean ρ π x T Φ`. -/
theorem act_cosetKernel_eq_smul_typeHeckeMean (hT : IsIntertwinerAt ρ x T)
    (hΦ : ∀ (j : J) (w : W), Φ (ρ j w) = π j (Φ w))
    (hfin : (MulAction.orbit J (QuotientGroup.mk x : G ⧸ J)).Finite) :
    act J π (cosetKernel ρ x T) Φ =
      (Nat.card (MulAction.orbit J (QuotientGroup.mk x : G ⧸ J)) : ℂ) •
        typeHeckeMean ρ π x T Φ := by
  classical
  set X := MulAction.orbit J (QuotientGroup.mk x : G ⧸ J) with hX
  have : Fintype X := hfin.fintype
  set ρ' := Representation.linHom ρ (π.comp J.subtype) with hρ'
  set v : W →ₗ[ℂ] V := π x ∘ₗ Φ ∘ₗ T with hv
  set φ : G → W →ₗ[ℂ] V := fun g => π g ∘ₗ Φ ∘ₗ cosetKernel ρ x T g⁻¹ with hφ
  have hf := isHeckeKernel_cosetKernel hT
  have hinv : IsRightInvariant J φ := isRightInvariant_act hf hΦ
  have hleft : ∀ (a : J) (g : G), φ (a * g) = ρ' a (φ g) := by
    intro a g
    simp only [hφ]
    rw [act_summand_left_mul hf a g]
    rfl
  have hφx : φ x = v := by
    simp only [hφ, hv, cosetKernel_inv hT]
  have hsmul : ∀ (a : J) (c : G ⧸ J), φ (a • c).out = ρ' a (φ c.out) := by
    intro a c
    have : (a • c : G ⧸ J) = QuotientGroup.mk ((a : G) * c.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [this, hinv.apply_out, hleft]
  have hsupp : Function.support (fun c : G ⧸ J => φ c.out) ⊆ X := by
    intro c hc
    have hk : cosetKernel ρ x T (c.out)⁻¹ ≠ 0 := fun h0 =>
      hc (by simp only [hφ, h0, LinearMap.comp_zero])
    by_contra hcX
    apply hk
    apply cosetKernel_of_not_mem
    rintro ⟨a, b, hab⟩
    apply hcX
    refine ⟨b⁻¹, ?_⟩
    have hc' : c.out = ((b⁻¹ : J) : G) * x * ((a⁻¹ : J) : G) := by
      rw [← inv_inv c.out, hab]
      push_cast
      group
    rw [← QuotientGroup.out_eq' c]
    change (QuotientGroup.mk (((b⁻¹ : J) : G) * x) : G ⧸ J) = QuotientGroup.mk c.out
    rw [hc']
    exact QuotientGroup.eq.mpr (by
      rw [show (((b⁻¹ : J) : G) * x)⁻¹ * (((b⁻¹ : J) : G) * x * ((a⁻¹ : J) : G)) =
        ((a⁻¹ : J) : G) by group]
      exact (a⁻¹).2)
  have hmem : ∀ c : X, φ c.1.out ∈ Compact.orbit ρ' v := by
    rintro ⟨c, a, rfl⟩
    refine ⟨a, ?_⟩
    rw [hsmul, ← hφx, hinv.apply_out]
  let m : X →[J] Compact.orbit ρ' v :=
    { toFun := fun c => ⟨φ c.1.out, hmem c⟩
      map_smul' := fun a c => Subtype.ext (hsmul a c.1) }
  have hm : Function.Surjective m := by
    rintro ⟨y, a, rfl⟩
    refine ⟨⟨a • (QuotientGroup.mk x : G ⧸ J), a, rfl⟩, Subtype.ext ?_⟩
    change φ (a • (QuotientGroup.mk x : G ⧸ J)).out = ρ' a v
    rw [hsmul, hinv.apply_out, hφx]
  have : Finite (Compact.orbit ρ' v) := Finite.of_surjective m hm
  have : Fintype (Compact.orbit ρ' v) := Fintype.ofFinite _
  have : Nonempty X := ⟨⟨QuotientGroup.mk x, MulAction.mem_orbit_self _⟩⟩
  have hmean := Compact.finiteMean_comp m (fun y : Compact.orbit ρ' v => y.val)
  have hcard : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : act J π (cosetKernel ρ x T) Φ = ∑ c : X, φ c.1.out := by
    change ∑ᶠ c : G ⧸ J, φ c.out = _
    rw [finsum_eq_finsetSum_of_support_subset _ (s := X.toFinset) (by simpa using hsupp),
      ← Finset.sum_set_coe]
  rw [hsum, Nat.card_eq_fintype_card]
  unfold typeHeckeMean
  rw [← hρ', ← hv, Compact.orbitMean_eq_finiteMean, ← hmean]
  unfold Compact.finiteMean
  rw [smul_smul, mul_inv_cancel₀ hcard, one_smul]
  rfl

end Generic

/-- If `J` is a compact open subgroup of a topological group `G`, the orbit of each coset `yJ`
under left multiplication by `J` is finite. -/
theorem finite_orbit_mk_of_isCompact_isOpen {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {J : Subgroup G} (hc : IsCompact (J : Set G))
    (ho : IsOpen (J : Set G)) (y : G) :
    (MulAction.orbit J (QuotientGroup.mk y : G ⧸ J)).Finite := by
  have := QuotientGroup.discreteTopology ho
  have : MulAction.orbit J (QuotientGroup.mk y : G ⧸ J) =
      (fun g : G => (QuotientGroup.mk (g * y) : G ⧸ J)) '' (J : Set G) := by
    ext c
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  rw [this]
  exact (hc.image (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))).finite_of_discrete

/-- The reduction: invertibility of the Hecke kernels on one double coset implies injectivity of
the Hecke operators. The field and type-carrier universes are shared, and the conclusion has an
independent universe for the ambient representation carrier. -/
def PositiveDepthTypeHeckeInjectivityReductionStatement : Prop :=
  PositiveDepthTypeHeckeInvertibilityStatement.{uF, uρ} →
    PositiveDepthTypeHeckeInjectivityStatement.{uF, uρ, uπ}

theorem positiveDepthTypeHeckeInjectivityReduction :
    PositiveDepthTypeHeckeInjectivityReductionStatement.{uF, uρ, uπ} := by
  intro hinv F _ _ _ _ n hn ψF J ρ S q e hdata x hx Θ hΘ π Φ h0
  obtain ⟨p, hp, hpf, hfp, -⟩ := hinv F n hn ψF J ρ S q e hdata x hx Θ hΘ
  obtain ⟨hc, ho⟩ := (GLSimpleTypeData.positiveDepth S q e hdata).isCompact_isOpen
  have hT := isIntertwinerAt_of_intertwiningSpace Θ
  have hfin := finite_orbit_mk_of_isCompact_isOpen hc ho
  have hcf : IsCosetFinite J (cosetKernel ρ.representation x Θ.toLinearMap) :=
    isCosetFinite_cosetKernel (hfin x⁻¹) (hfin x)
  refine intertwiningMap_eq_zero_of_conv_eq_unit (isHeckeKernel_cosetKernel hT) hp hcf hpf hfp
    Φ ?_
  rw [act_cosetKernel_eq_smul_typeHeckeMean hT
    (fun j w => Representation.IntertwiningMap.isIntertwining _ _ Φ j w) (hfin x), h0,
    smul_zero]

end Langlands.BushnellKutzko
