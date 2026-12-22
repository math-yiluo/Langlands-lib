import Langlands.Stabilization.Elliptic.SL2.Comparison
import Langlands.Stabilization.Elliptic.SL2.DualProof
import Langlands.Stabilization.Elliptic.KottwitzGroupProof
import Langlands.Stabilization.Coefficient.SL2CoefficientProof

/-! # The nontrivial fixed character and the matrix endoscopic element: proof -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Coefficient GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open Endoscopy.Data.SL2EllipticTorus Multiplicative

set_option autoImplicit false

namespace ComparisonProof

/-! ### Fixed points of character modules -/

section Fixed

variable {Γ M N : Type*} [Group Γ] [AddCommGroup M] [AddCommGroup N]

/-- An equivariant isomorphism of character modules identifies the fixed points,
by composition of characters. -/
def fixedDualCongr {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} (e : M ≃ₗ[ℤ] N)
    (he : ∀ σ x, e (ρ σ x) = τ σ (e x)) : fixedDual τ ≃* fixedDual ρ where
  toFun κ := ⟨κ.val.comp e.toLinearMap.toAddMonoidHom.toMultiplicative, fun σ x => by
    change κ.val (ofAdd (e (ρ σ x))) = κ.val (ofAdd (e x))
    rw [he]
    exact κ.property σ (e x)⟩
  invFun κ := ⟨κ.val.comp e.symm.toLinearMap.toAddMonoidHom.toMultiplicative, fun σ y => by
    change κ.val (ofAdd (e.symm (τ σ y))) = κ.val (ofAdd (e.symm y))
    have h : e.symm (τ σ y) = ρ σ (e.symm y) := by
      apply e.injective
      rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [h]
    exact κ.property σ _⟩
  left_inv κ := Subtype.ext (MonoidHom.ext fun x => by
    change κ.val (ofAdd (e (e.symm (toAdd x)))) = κ.val x
    rw [LinearEquiv.apply_symm_apply, ofAdd_toAdd])
  right_inv κ := Subtype.ext (MonoidHom.ext fun x => by
    change κ.val (ofAdd (e.symm (e (toAdd x)))) = κ.val x
    rw [LinearEquiv.symm_apply_apply, ofAdd_toAdd])
  map_mul' _ _ := rfl

/-- The fixed points carry a Hausdorff topology: a character is determined by its values. -/
theorem t2Space_fixedDual (ρ : Representation ℤ Γ M) : T2Space (fixedDual ρ) := by
  refine T2Space.of_injective_continuous (f := Endoscopy.LocalDuality.coordinates ρ) (fun κ η h => ?_)
    continuous_induced_dom
  exact Subtype.ext (MonoidHom.ext fun x => congrFun h (toAdd x))

/-- A finite group of fixed points is discrete, so its component group is itself. -/
theorem card_components_of_finite (ρ : Representation ℤ Γ M) [Finite (fixedDual ρ)] :
    Nat.card (Components ρ) = Nat.card (fixedDual ρ) := by
  have := t2Space_fixedDual ρ
  have h : Subgroup.connectedComponentOfOne (fixedDual ρ) = ⊥ :=
    SetLike.ext' (connectedComponent_eq_singleton (1 : fixedDual ρ))
  change (Subgroup.connectedComponentOfOne (fixedDual ρ)).index = _
  rw [h, Subgroup.index_bot]

/-- Trivial fixed points have one component. -/
theorem card_components_of_subsingleton (ρ : Representation ℤ Γ M)
    [Subsingleton (fixedDual ρ)] : Nat.card (Components ρ) = 1 := by
  have : Subsingleton (Components ρ) := ⟨fun x y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [Subsingleton.elim x y]⟩
  exact Nat.card_of_subsingleton (1 : Components ρ)

/-- Characters of the zero module are trivial. -/
theorem subsingleton_fixedDual [Subsingleton M] (ρ : Representation ℤ Γ M) :
    Subsingleton (fixedDual ρ) :=
  ⟨fun κ η => Subtype.ext (MonoidHom.ext fun x => by
    have hx : x = 1 := by rw [← ofAdd_toAdd x, Subsingleton.elim (toAdd x) 0, ofAdd_zero]
    rw [hx, map_one, map_one])⟩

end Fixed

/-! ### The preimage torus along identity covers -/

section Cover

variable {F : Type} [Field F]

/-- Along identity cover maps the projection from the preimage torus is an isomorphism. -/
theorem isIso_scToTorus {d : F} [Fact (¬ IsSquare d)] (m : TorusModel d) :
    IsIso m.choice.scToTorus := by
  have : IsIso (𝟙 (group F) ≫ 𝟙 (group F)) := by
    rw [Category.comp_id]
    infer_instance
  have hs : IsIso (subgroupIntersectionSnd (𝟙 (group F) ≫ 𝟙 (group F)) m.inclusion) :=
    Limits.pullback_snd_iso_of_left_iso _ _
  let e := @asIso _ _ _ _ (subgroupIntersectionSnd (𝟙 (group F) ≫ 𝟙 (group F)) m.inclusion) hs
  exact ⟨⟨Additive.ofMul e.inv, congrArg Additive.ofMul e.hom_inv_id,
    congrArg Additive.ofMul e.inv_hom_id⟩⟩

variable {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)

/-- An isomorphism from the preimage torus is a bijection on geometric cocharacters. -/
theorem corootMap_bijective [IsIso a.scToTorus] :
    Function.Bijective (a.corootMap (AlgebraicClosure F)) := by
  let f := (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.scToTorus
  have : IsIso f := Functor.map_isIso _ _
  constructor
  · intro ν ν' h
    have h' : ν ≫ f = ν' ≫ f := h
    exact (cancel_mono f).1 h'
  · intro μ
    refine ⟨μ ≫ CategoryTheory.inv f, ?_⟩
    change (μ ≫ CategoryTheory.inv f) ≫ f = μ
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The two Galois kernels agree when the preimage torus maps isomorphically. -/
theorem torusAction_ker [IsIso a.scToTorus] : (torusAction a).ker = (scAction a).ker := by
  obtain ⟨hinj, hsurj⟩ := corootMap_bijective a
  ext σ
  simp only [MonoidHom.mem_ker]
  constructor
  · intro h
    refine LinearMap.ext fun ν => hinj ?_
    rw [← a.corootMap_galois, h]
    rfl
  · intro h
    refine LinearMap.ext fun x => ?_
    obtain ⟨ν, rfl⟩ := hsurj x
    rw [a.corootMap_galois, h]
    rfl

/-- The quotient by the coroot image vanishes when the preimage torus maps isomorphically. -/
theorem subsingleton_atChoice [IsIso a.scToTorus] :
    Subsingleton (a.atChoice (AlgebraicClosure F)) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, rfl⟩ := (a.corootImage (AlgebraicClosure F)).mkQ_surjective x
  obtain ⟨v, rfl⟩ := (a.corootImage (AlgebraicClosure F)).mkQ_surjective y
  obtain ⟨ν, hν⟩ := (corootMap_bijective a).2 (u - v)
  exact (Submodule.Quotient.eq _).2 ⟨ν, hν⟩

end Cover

/-! ### The embedding of the quadratic algebra -/

section Embedding

variable {F : Type} [Field F] {E : Quadratics F}

/-- The embedding of the quadratic algebra given by the presentation and the inclusion
of the quadratic field. -/
def embedding (p : Presentation E) :
    Endoscopy.EllipticSL2.Extension p.d →ₐ[F] AlgebraicClosure F :=
  (IntermediateField.val E.val).comp p.equiv.toAlgHom

/-- A Galois element fixes this embedding exactly when it fixes the quadratic field. -/
theorem comp_embedding_eq_iff (p : Presentation E) (σ : Gal(AlgebraicClosure F/F)) :
    σ.toAlgHom.comp (embedding p) = embedding p ↔ σ ∈ E.val.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := p.equiv.surjective ⟨x, hx⟩
    have h' := AlgHom.congr_fun h y
    have hx' : embedding p y = x := congrArg Subtype.val hy
    rw [AlgHom.comp_apply, hx'] at h'
    exact h'
  · intro h
    refine AlgHom.ext fun y => ?_
    simp only [embedding, AlgHom.comp_apply]
    exact h _ (p.equiv y).property

end Embedding

/-! ### Sign actions -/

section Sign

variable {Γ M N : Type*} [Group Γ] [AddCommGroup M] [AddCommGroup N] (H : Subgroup Γ)

/-- The action is trivial on `H` and by the sign outside `H`. -/
def IsSign (ρ : Representation ℤ Γ M) : Prop :=
  (∀ σ ∈ H, ∀ x, ρ σ x = x) ∧ ∀ σ ∉ H, ∀ x, ρ σ x = -x

/-- A sign action on a module with an element of order not dividing two has kernel `H`. -/
theorem IsSign.ker_eq {ρ : Representation ℤ Γ M} (h : IsSign H ρ) {x₀ : M} (hx₀ : x₀ ≠ -x₀) :
    ρ.ker = H := by
  ext σ
  rw [MonoidHom.mem_ker]
  constructor
  · intro hσ
    by_contra hn
    have h1 := h.2 σ hn x₀
    rw [hσ] at h1
    exact hx₀ h1
  · intro hσ
    exact LinearMap.ext fun x => h.1 σ hσ x

/-- Any linear isomorphism between two sign actions for the same subgroup is equivariant. -/
theorem IsSign.equivariant {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (hρ : IsSign H ρ) (hτ : IsSign H τ) (e : M ≃ₗ[ℤ] N) (σ : Γ) (x : M) :
    e (ρ σ x) = τ σ (e x) := by
  by_cases hσ : σ ∈ H
  · rw [hρ.1 σ hσ, hτ.1 σ hσ]
  · rw [hρ.2 σ hσ, hτ.2 σ hσ, map_neg]

/-- A coordinate in which the action is by the signs. -/
theorem isSign_of_coordinate {ρ : Representation ℤ Γ M} (w : M ≃+ ℤ)
    (hw : ∀ σ x, (σ ∈ H → w (ρ σ x) = w x) ∧ (σ ∉ H → w (ρ σ x) = -w x)) : IsSign H ρ :=
  ⟨fun σ hσ x => w.injective ((hw σ x).1 hσ),
    fun σ hσ x => w.injective (by rw [map_neg]; exact (hw σ x).2 hσ)⟩

/-- A cyclic module with kernel `H` whose generator changes sign outside `H`. -/
theorem isSign_of_generator {ρ : Representation ℤ Γ M} (e : ℤ ≃ₗ[ℤ] M) (hker : ρ.ker = H)
    (hs : ∀ σ ∉ H, ρ σ (e 1) = -e 1) : IsSign H ρ := by
  refine ⟨fun σ hσ x => ?_, fun σ hσ x => ?_⟩
  · rw [← hker] at hσ
    rw [MonoidHom.mem_ker.1 hσ]
    rfl
  · obtain ⟨n, rfl⟩ := e.surjective x
    have hn : e n = n • e 1 := by rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [hn, map_zsmul, hs σ hσ, smul_neg]

/-- In a module isomorphic to `ℤ` the preimage of `1` is not its own negative. -/
theorem symm_one_ne_neg (w : M ≃+ ℤ) : w.symm 1 ≠ -w.symm 1 := by
  intro h
  have h2 := congrArg w h
  rw [map_neg, AddEquiv.apply_symm_apply] at h2
  omega

end Sign

/-! ### The character correspondence and the coefficient -/

section Comparison

variable {F : Type} [Field F] [NumberField F] {E : Quadratics F} (D : TorusDatum E)
  (a : Choice F (group F))

/-- An equivariant identification of the lattices gives the matrix point of every
Kottwitz character, and the nonidentity character gives `s`. -/
theorem corresponds_of (htop : kottwitzGroup a = ⊤)
    (e : D.data.H.M ≃ₗ[ℤ] a.scLattice (AlgebraicClosure F))
    (he : ∀ σ x, e (D.data.H.ρ σ x) = scAction a σ (e x)) : Corresponds D a := by
  obtain ⟨-, -, hfix, -⟩ := sl2Centres E.val E.property
  obtain ⟨-, ⟨e', he'⟩, -, -, -, -⟩ := fixedCoordinates D.data
  let k : kottwitzGroup a ≃* fixedDual (scAction a) :=
    (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  let c : fixedDual (scAction a) ≃* fixedDual D.data.H.ρ := fixedDualCongr e he
  let j : kottwitzGroup a ≃* fixedH (slTwoDatum E.val E.property) :=
    k.trans (c.trans e'.toMulEquiv.symm)
  refine ⟨e, j, he, fun κ => ?_, fun κ hκ => ?_⟩
  · have h := he' (e'.symm (c (k κ)))
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    exact h.symm
  · have hne : j κ ≠ 1 := fun h => hκ (j.injective (h.trans j.map_one.symm))
    rcases (hfix (j κ).val).1 (j κ).property with h | h
    · exact absurd (Subtype.ext h) hne
    · exact h

/-- The relative Tamagawa factors and the coefficient, from the kernel of the torus
action, the trivial fixed centre, the bijection onto the Kottwitz group and its order. -/
theorem hasCoefficientFactors_of [IsIso a.scToTorus]
    (htker : (torusAction a).ker = E.val.fixingSubgroup)
    (hcen : Subsingleton (fixedDual (centreAction a)))
    (hbij : Function.Bijective (torusToKottwitz a))
    (hcard : Nat.card (kottwitzGroup a) = 2) : HasCoefficientFactors D a := by
  obtain ⟨hGk, -, -, -, hOut, -, -, -, -, -, hkc, -⟩ :=
    (sl2Coefficient E.val E.property).2 D.data D.coordinates
  obtain ⟨-, hGsub, -, -⟩ := D.coordinates
  have hGtau : D.data.G.tau = 1 := by
    have := hGsub
    have := subsingleton_fixedDual D.data.G.ρ
    unfold CentreModel.tau tauOne
    rw [card_components_of_subsingleton,
      show Nat.card (kerOne D.data.G.ρ D.data.G.smooth) = 1 from hGk]
    norm_num
  have hHtau : D.data.H.tau = 2 := by
    have h := hkc
    unfold kottwitzCoefficient at h
    rw [hGtau, hOut] at h
    have h2 : D.data.H.tau⁻¹ = 2⁻¹ := by
      push_cast at h
      linarith
    rw [← inv_inv D.data.H.tau, h2, inv_inv]
  have hcenτ : tauOne (centreAction a) (centreAction_open a) = 1 := by
    have := hcen
    have := subsingleton_atChoice a
    have : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
    unfold tauOne
    rw [card_components_of_subsingleton, SL2CoefficientProof.kerOne_card_eq_one (centreAction a)
      (centreAction_open a) (SL2CoefficientProof.isCyclic_of_subsingleton_module _)]
    norm_num
  have htorτ : tauOne (torusAction a) (torusAction_open a) = 2 := by
    have : Module.Finite ℤ (a.lattice (AlgebraicClosure F)) :=
      (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).finite_cocharacterLattice
    have hc2 : Nat.card (fixedDual (torusAction a)) = 2 := by
      rw [Nat.card_eq_of_bijective _ hbij, hcard]
    have : Finite (fixedDual (torusAction a)) :=
      Nat.finite_of_card_ne_zero (by rw [hc2]; norm_num)
    unfold tauOne
    rw [card_components_of_finite, hc2, SL2CoefficientProof.kerOne_card_eq_one (torusAction a)
      (torusAction_open a) (SL2CoefficientProof.isCyclic_of_ker E.val E.property _ htker)]
    norm_num
  refine ⟨hcenτ.trans hGtau.symm, hGtau, htorτ.trans hHtau.symm, hHtau, ?_⟩
  unfold TorusDatum.iota
  rw [hkc, hcard, hOut]
  norm_num

/-- The comparison for a choice whose torus is the norm-one torus and whose preimage
torus maps isomorphically, given the dual computation. -/
theorem comparison_at (hdual : DualStatement) (p : Presentation E) [Fact (¬ IsSquare p.d)]
    (ht : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F)
      (Endoscopy.EllipticSL2.Extension p.d))
    [hiso : IsIso a.scToTorus] :
    (torusAction a).ker = E.val.fixingSubgroup ∧
      (scAction a).ker = E.val.fixingSubgroup ∧
      Corresponds D a ∧
      Subsingleton (CentreSha a) ∧ Subsingleton (TorusSha a) ∧
      HasCoefficientFactors D a := by
  obtain ⟨-, hcen, htop, hbij, hcard, hsign⟩ := hdual F p.d a ht hiso
  obtain ⟨w, -, -, hw, -, -⟩ := hsign (embedding p)
  have hsc : IsSign E.val.fixingSubgroup (scAction a) :=
    isSign_of_coordinate _ w fun σ x =>
      ⟨fun hσ => (hw σ x).1 ((comp_embedding_eq_iff p σ).2 hσ),
        fun hσ => (hw σ x).2 fun h => hσ ((comp_embedding_eq_iff p σ).1 h)⟩
  have hscker : (scAction a).ker = E.val.fixingSubgroup :=
    IsSign.ker_eq _ hsc (symm_one_ne_neg w)
  have htker : (torusAction a).ker = E.val.fixingSubgroup := (torusAction_ker a).trans hscker
  obtain ⟨-, -, hHker, e₀, -, he₀⟩ := D.coordinates
  have hH : IsSign E.val.fixingSubgroup D.data.H.ρ := isSign_of_generator _ e₀ hHker he₀
  let e : D.data.H.M ≃ₗ[ℤ] a.scLattice (AlgebraicClosure F) :=
    e₀.symm.trans w.symm.toIntLinearEquiv
  refine ⟨htker, hscker, corresponds_of D a htop e (IsSign.equivariant _ hH hsc e), ?_, ?_,
    hasCoefficientFactors_of D a htker hcen hbij hcard⟩
  · have : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
    have := subsingleton_atChoice a
    exact (kerOneFacts (centreAction a) (centreAction_open a)).2
      (SL2CoefficientProof.isCyclic_of_subsingleton_module _)
  · have : Module.Finite ℤ (a.lattice (AlgebraicClosure F)) :=
      (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).finite_cocharacterLattice
    exact (kerOneFacts (torusAction a) (torusAction_open a)).2
      (SL2CoefficientProof.isCyclic_of_ker E.val E.property _ htker)

end Comparison

end ComparisonProof

open ComparisonProof in
/-- The comparison follows from the dual computation for the norm-one torus. -/
theorem comparison_of_dual (hdual : DualStatement) : ComparisonStatement := by
  intro F _ _ E p
  have : Fact (¬ IsSquare p.d) := ⟨p.nonsquare⟩
  intro m D
  exact comparison_at D m.choice hdual p (Iso.refl _) (hiso := isIso_scToTorus m)

/-- The comparison of the sign action, the fixed characters, the localization kernels and
the relative Tamagawa factors for the norm-one torus in `SL₂`. -/
theorem normOne_comparison : ComparisonStatement :=
  comparison_of_dual normOne_kottwitzGroup

end Langlands.Stabilization.Elliptic.SL2
