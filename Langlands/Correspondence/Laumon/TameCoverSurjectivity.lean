import Langlands.Correspondence.Laumon.TameCoverGeneration
import Langlands.Correspondence.Laumon.CompletionRamificationProof
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.WeilGroupDense
import Langlands.Correspondence.Laumon.TameInertia

/-!
# Surjectivity of the local monodromy onto the tame quotient of the punctured line

Over a finite field `k`, every element `g` of `π₁(𝔾_m)` at the geometric point of an end agrees,
on the Kummer covers and on the constant covers, with the local monodromy of some `σ`
(`exists_gmLocalMonodromy_kummerOrConstant`, statement (B) of `tamePuncturedLineEquivalence_of`),
assuming `LocalTameInertiaQuotientStatement`. Together with `TameCoverGeneration` this proves
`TamePuncturedLineEquivalenceStatement` from `GeometricTameKummerCofinalityStatement` and
`LocalTameInertiaQuotientStatement` (`tamePuncturedLineEquivalence_of_cofinality_of_localTameInertia`;
Laumon (1987), (2.1.1) and Lemme (2.2.2.1)).

* **Constant covers** (`exists_gmLocalMonodromy_constantCover`). The image of a Weil element of
  degree one of `k((t))` is a geometric Frobenius of the end field (`exists_endGeometricFrobenius`,
  from `henselianCompletionRamification`); its local monodromy acts on the constant covers as
  weil-conjectures's geometric Frobenius (`gmLocalMonodromy_smul_eq_geometricFrobenius`). At a
  geometric point with values in `k̄`, the image of the local monodromy together with the kernel on
  the constant covers is a closed subgroup containing the Weil group, hence everything
  (weil-conjectures's `eq_top_of_forall_mem_weilGroup`).
* **Kummer covers** (`exists_inertia_kummer`). For an element acting trivially on the constant
  covers, the morphism `kummerRatioMap` from the fibre product of the Kummer cover `u ^ n = x` with
  itself to the constant cover of the `n`-th roots of unity, given by the ratio of the two
  tautological roots, shows that all roots are multiplied by the same root of unity
  (`exists_gmKummerRoot_smul_eq_mul`); the morphisms `u ↦ u ^ d` (`kummerPowMap`) make these
  multipliers a compatible family (`multiplier_compat`), an element of `TameRoots`. By
  `LocalTameInertiaQuotientStatement` and `henselianCompletionRamification` it is realized on the
  roots of `t` by an inertia element (`exists_inertia_component`), whose local monodromy acts on the
  Kummer covers as the given element (`gmKummerRoot_smul_of_component`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial Limits PreGaloisCategory

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Frobenius

variable (k : Type u) [Field k] [Finite k]

open Langlands.Weil.Local.SepClosed in
/-- **A geometric Frobenius of the end field.** The image in `Gal(Ω/endField k)` of a Weil element
of degree one acts on the constants as the geometric Frobenius `a ↦ a ^ (1 / q)`
(`henselianCompletionRamification`, clause 3). -/
theorem exists_endGeometricFrobenius :
    ∃ σ : Gal(endGenericClosure k/endField k), ∀ a ∈ endConstants k, σ a ^ Nat.card k = a := by
  let w := localGeometricFrobenius (LaurentSeries k) (SeparableClosure (LaurentSeries k))
  have hd : localDegreeInt (LaurentSeries k) (SeparableClosure (LaurentSeries k)) w = 1 := by
    rw [localDegreeInt, localGeometricFrobenius_degree]
    rfl
  refine ⟨completionRestriction k (localProjection _ _ w), fun a ha => ?_⟩
  have h := (henselianCompletionRamification k).2.2.1 w ⟨a, ha⟩
  rw [hd] at h
  simpa using h

variable {k}

/-- The local monodromy of a geometric Frobenius acts on the constant covers as weil-conjectures's
geometric Frobenius. -/
theorem gmLocalMonodromy_smul_eq_geometricFrobenius (e : FourierEnd)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : ∀ a ∈ endConstants k, σ a ^ Nat.card k = a)
    (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k)
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj
      (Scheme.FiniteEtale.constantCover (gmStructure k) A)) :
    gmLocalMonodromy k e σ • x =
      Scheme.FiniteEtale.geometricFrobenius (gmStructure k) (gmEndPoint k e) A x := by
  have key : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).map
      (Scheme.FiniteEtale.arithmeticFrobenius (gmStructure k) A).hom
        (gmLocalMonodromy k e σ • x) = x := by
    apply (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A).injective
    apply Subtype.ext
    change (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A
      ((Scheme.FiniteEtale.fiber (gmEndPoint k e)).map
        (Scheme.FiniteEtale.constantCoverHom (gmStructure k) A.frobenius.toAlgHom)
          (gmLocalMonodromy k e σ • x))).1 = _
    rw [Scheme.FiniteEtale.fiberConstantCoverEquiv_fiber_map,
      fiberConstantCoverEquiv_gmLocalMonodromy_smul]
    set φ := (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A x).1
    have hφ : φ.comp (algebraMap k A.1) = endPointConstantHom k :=
      (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A x).2.trans
        (baseRingHom_gmEndPoint k e)
    ext a
    obtain ⟨ω, hω, hωa⟩ := exists_mem_endConstants_of_eval₂_eq_zero k (φ a) (minpoly k a)
      (minpoly.monic (Algebra.IsIntegral.isIntegral a))
      (by rw [← hφ, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero])
    change fieldGaloisLift (endField k) (endGenericClosure k) σ (φ (A.frobenius a)) = φ a
    rw [Scheme.FiniteEtale.FiniteEtaleAlgebra.frobenius_apply, map_pow, map_pow, ← hωa,
      endClosureInclusion, fieldGaloisLift_algebraMap, ← map_pow, hσ ω hω]
  have key' : (FintypeCat.equivEquivIso.symm ((Scheme.FiniteEtale.fiber (gmEndPoint k e)).mapIso
      (Scheme.FiniteEtale.arithmeticFrobenius (gmStructure k) A))) (gmLocalMonodromy k e σ • x) = x :=
    key
  exact Equiv.Perm.eq_inv_iff_eq.mpr key'

end Frobenius

section Conj

variable {C : Type*} [Category* C] {F F' : C ⥤ FintypeCat.{u}} (γ : F ≅ F')

/-- Conjugation of automorphisms of functors to finite sets along an isomorphism. -/
def autConjHom : Aut F →* Aut F' where
  toFun h := Aut.of (γ.symm ≪≫ h.asIso ≪≫ γ)
  map_one' := by
    apply Aut.ext
    ext X x
    simp
  map_mul' a b := by
    apply Aut.ext
    ext X x
    simp

theorem autConjHom_smul (h : Aut F) (X : C) (x : F.obj X) :
    autConjHom γ h • γ.hom.app X x = γ.hom.app X (h • x) := by
  change γ.hom.app X (h.asIso.hom.app X (γ.inv.app X (γ.hom.app X x))) = _
  rw [show γ.inv.app X (γ.hom.app X x) = x from ConcreteCategory.congr_hom (γ.hom_inv_id_app X) x]
  rfl

/-- Conjugation along an isomorphism of functors is continuous. -/
theorem continuous_autConjHom : Continuous (autConjHom γ) := by
  rw [(autEmbedding_isClosedEmbedding F').isInducing.continuous_iff]
  refine continuous_pi fun X ↦ ?_
  have hc : Continuous fun h : Aut F ↦ autEmbedding F h X :=
    (continuous_apply X).comp (autEmbedding_isClosedEmbedding F).continuous
  exact ((continuous_of_discreteTopology (β := Aut (F'.obj X))
    (f := fun a : Aut (F.obj X) ↦ Aut.of ((γ.app X).symm ≪≫ a.asIso ≪≫ γ.app X))).comp hc).congr
    fun h ↦ rfl

end Conj

section Kernel

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y)
  (P : ObjectProperty Y.FiniteEtale)

/-- The kernel of the action on the covers with a property is normal. -/
instance coverKernel_normal : (coverKernel t P).Normal :=
  ⟨fun n hn g E hE x => by rw [mul_smul, mul_smul, hn E hE, smul_inv_smul]⟩

/-- The kernel of the action on the covers with a property is closed. -/
theorem coverKernel_isClosed [ConnectedSpace Y] :
    IsClosed (coverKernel t P : Set (Aut (Scheme.FiniteEtale.fiber t))) := by
  have : (coverKernel t P : Set (Aut (Scheme.FiniteEtale.fiber t))) =
      ⋂ (E) (_ : P E) (x : (Scheme.FiniteEtale.fiber t).obj E), {g | g • x = x} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [this]
  exact isClosed_iInter fun E => isClosed_iInter fun _ => isClosed_iInter fun x =>
    isClosed_eq (continuous_id.smul continuous_const) continuous_const

end Kernel

section Density

variable {k : Type u} [Field k]

/-- The local monodromy is continuous. -/
theorem continuous_gmLocalMonodromy (e : FourierEnd) : Continuous (gmLocalMonodromy k e) :=
  (Scheme.FiniteEtale.continuous_pullbackPathHom _ _).comp
    (fieldGaloisToAut_isHomeomorph _ _).continuous

/-- The geometric Frobenius on the constant covers commutes with paths. -/
theorem geometricFrobenius_naturality [Finite k] {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsSepClosed Ω₁]
    [Field Ω₂] [IsSepClosed Ω₂] {s₁ : Spec (.of Ω₁) ⟶ gmOpen k} {s₂ : Spec (.of Ω₂) ⟶ gmOpen k}
    (γ : Scheme.FiniteEtale.fiber s₁ ≅ Scheme.FiniteEtale.fiber s₂)
    (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k)
    (x : (Scheme.FiniteEtale.fiber s₁).obj (Scheme.FiniteEtale.constantCover (gmStructure k) A)) :
    γ.hom.app _ (Scheme.FiniteEtale.geometricFrobenius (gmStructure k) s₁ A x) =
      Scheme.FiniteEtale.geometricFrobenius (gmStructure k) s₂ A (γ.hom.app _ x) := by
  set x' := Scheme.FiniteEtale.geometricFrobenius (gmStructure k) s₁ A x
  have hx : (Scheme.FiniteEtale.fiber s₁).map
      (Scheme.FiniteEtale.arithmeticFrobenius (gmStructure k) A).hom x' = x :=
    Scheme.FiniteEtale.fiber_map_arithmeticFrobenius_geometricFrobenius _ _ A x
  have hnat : γ.hom.app _ ((Scheme.FiniteEtale.fiber s₁).map
      (Scheme.FiniteEtale.arithmeticFrobenius (gmStructure k) A).hom x') =
      (Scheme.FiniteEtale.fiber s₂).map
        (Scheme.FiniteEtale.arithmeticFrobenius (gmStructure k) A).hom (γ.hom.app _ x') :=
    ConcreteCategory.congr_hom
      (γ.hom.naturality (Scheme.FiniteEtale.arithmeticFrobenius (gmStructure k) A).hom) x'
  rw [← hx, hnat]
  exact ((FintypeCat.equivEquivIso.symm ((Scheme.FiniteEtale.fiber s₂).mapIso
    (Scheme.FiniteEtale.arithmeticFrobenius (gmStructure k) A))).symm_apply_apply _).symm

/-- **(B1), the constant part of the surjectivity.** Over a finite field, every element `g` of
`π₁(𝔾_m)` at the geometric point of an end agrees with the local monodromy of some `σ` on the
constant covers. At a geometric point with values in `k̄` (reached by a path), the local monodromy
of the geometric Frobenius acts on the constant covers as the geometric Frobenius, so the closed
subgroup generated by the image of the local monodromy and the kernel on the constant covers
contains the Weil group, hence is everything (weil-conjectures's
`eq_top_of_forall_mem_weilGroup`). -/
theorem exists_gmLocalMonodromy_constantCover [Finite k] (e : FourierEnd)
    (g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e))) :
    ∃ σ : Gal(endGenericClosure k/endField k), g⁻¹ * gmLocalMonodromy k e σ ∈
      coverKernel (gmEndPoint k e)
        (fun E => ∃ A, E = Scheme.FiniteEtale.constantCover (gmStructure k) A) := by
  have := connectedSpace_geometricFiber k
  obtain ⟨t, -⟩ :=
    (gmStructure k).geometricFiberToAlgebraicClosure.exists_comp_eq_id_of_isAlgClosed
  obtain ⟨γ⟩ := nonempty_iso_of_fiberFunctor (Scheme.FiniteEtale.fiber (gmEndPoint k e))
    (Scheme.FiniteEtale.fiber (t ≫ (gmStructure k).geometricFiberProj))
  obtain ⟨G, _, _⟩ :=
    Scheme.FiniteEtale.exists_isFundamentalGroup (t ≫ (gmStructure k).geometricFiberProj)
  obtain ⟨σF, hσF⟩ := exists_endGeometricFrobenius k
  let Pc : ObjectProperty (gmOpen k : Scheme.{u}).FiniteEtale :=
    fun E => ∃ A, E = Scheme.FiniteEtale.constantCover (gmStructure k) A
  let ρ' := (autConjHom γ).comp (gmLocalMonodromy k e)
  have hρ' : Continuous ρ' := (continuous_autConjHom γ).comp (continuous_gmLocalMonodromy e)
  let S' := ρ'.range ⊔ coverKernel (t ≫ (gmStructure k).geometricFiberProj) Pc
  have hS' : IsClosed (S' : Set (Aut (Scheme.FiniteEtale.fiber
      (t ≫ (gmStructure k).geometricFiberProj)))) := by
    change IsClosed (↑(ρ'.range ⊔ coverKernel (t ≫ (gmStructure k).geometricFiberProj) Pc) :
      Set (Aut (Scheme.FiniteEtale.fiber (t ≫ (gmStructure k).geometricFiberProj))))
    rw [Subgroup.mul_normal]
    exact (coverKernel_isClosed _ Pc).mul_left_of_isCompact
      (by rw [MonoidHom.coe_range]; exact isCompact_range hρ')
  let S : Subgroup G := S'.comap (toAut (Scheme.FiniteEtale.fiber
    (t ≫ (gmStructure k).geometricFiberProj)) G)
  have hS : IsClosed (S : Set G) := hS'.preimage (toAut_continuous _ G)
  have hF : ∀ A y, ρ' σF • y = Scheme.FiniteEtale.geometricFrobenius (gmStructure k)
      (t ≫ (gmStructure k).geometricFiberProj) A y := by
    intro A y
    obtain ⟨x, rfl⟩ : ∃ x, γ.hom.app _ x = y :=
      ⟨γ.inv.app _ y, ConcreteCategory.congr_hom (γ.inv_hom_id_app _) y⟩
    change autConjHom γ (gmLocalMonodromy k e σF) • γ.hom.app _ x = _
    rw [autConjHom_smul, gmLocalMonodromy_smul_eq_geometricFrobenius e σF hσF A x]
    exact geometricFrobenius_naturality γ A x
  have hFpow : ∀ (n : ℤ) A y, (ρ' σF) ^ n • y = (Scheme.FiniteEtale.geometricFrobenius
      (gmStructure k) (t ≫ (gmStructure k).geometricFiberProj) A ^ n) y := by
    intro n A y
    have hperm : MulAction.toPerm (ρ' σF) = Scheme.FiniteEtale.geometricFrobenius
        (gmStructure k) (t ≫ (gmStructure k).geometricFiberProj) A :=
      Equiv.ext (hF A)
    rw [← hperm]
    exact congrArg (fun p : Equiv.Perm _ => p y) (map_zpow (MulAction.toPermHom _ _) (ρ' σF) n)
  have hW : ∀ w ∈ Scheme.FiniteEtale.weilGroup (gmStructure k)
      (t ≫ (gmStructure k).geometricFiberProj) G, w.1 ∈ S := by
    intro w hw
    rw [Scheme.FiniteEtale.mem_weilGroup_iff] at hw
    change toAut _ G w.1 ∈ S'
    have hsplit : toAut _ G w.1 = ρ' (σF ^ w.2.toAdd) *
        ((ρ' (σF ^ w.2.toAdd))⁻¹ * toAut _ G w.1) := by group
    rw [hsplit]
    refine S'.mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ?_)
    rintro E ⟨A, rfl⟩ y
    rw [mul_smul, inv_smul_eq_iff, map_zpow, hFpow]
    change (toAut _ G w.1).asIso.hom.app _ y = _
    rw [toAut_hom_app_apply, hw A y]
  have htop := Scheme.FiniteEtale.eq_top_of_forall_mem_weilGroup (gmStructure k) G S hS hW
  have hg : autConjHom γ g ∈ S' := by
    have hx : (toAutMulEquiv _ G).symm (autConjHom γ g) ∈ S := htop ▸ Subgroup.mem_top _
    change toAut _ G ((toAutMulEquiv _ G).symm (autConjHom γ g)) ∈ S' at hx
    rwa [← toAutMulEquiv_apply, MulEquiv.apply_symm_apply] at hx
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hg
  obtain ⟨_, ⟨σ, rfl⟩, z, hz, hyz⟩ := hg
  refine ⟨σ, fun E hE x => ?_⟩
  have hinj : Function.Injective (γ.hom.app E) :=
    ((ConcreteCategory.isIso_iff_bijective (γ.hom.app E)).1 inferInstance).1
  apply hinj
  rw [← autConjHom_smul, map_mul, map_inv]
  change (((autConjHom γ) g)⁻¹ * ρ' σ) • _ = _
  rw [← hyz, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact (inv_smul_eq_iff.mpr (hz E hE _).symm)

end Density


section KummerSquare

/-- The value at a point of a global function pulled back from a spectrum. -/
theorem pointRingHom_appTop_ΓSpecIso_inv {X : Scheme.{u}} {R : CommRingCat.{u}} {Ω : Type u}
    [Field Ω] (g : Spec (.of Ω) ⟶ X) (h : X ⟶ Spec R) (b : R) :
    (Scheme.pointRingHom g).hom (h.appTop ((Scheme.ΓSpecIso R).inv b)) =
      (Spec.preimage (g ≫ h)).hom b := by
  rw [pointRingHom_eq]
  change (Scheme.ΓSpecIso _).hom ((g ≫ h).appTop ((Scheme.ΓSpecIso R).inv b)) = _
  conv_lhs => rw [← Spec.map_preimage (g ≫ h)]
  rw [← CommRingCat.comp_apply ((Scheme.ΓSpecIso R).inv), ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply, Iso.inv_hom_id_apply]

/-- The tautological `n`-th root of `f` on the Kummer cover. -/
def kummerTautologicalRoot (Y : Scheme.{u}) (n : ℕ) (f : Γ(Y, ⊤)) : Γ(Y.kummerCover n f, ⊤) :=
  (pullback.snd Y.toSpecΓ (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(Y, ⊤) (Scheme.KummerAlgebra Y n f))))).appTop
      ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root _))

variable {Y : Scheme.{u}} {n : ℕ} [NeZero n] {f : Γ(Y, ⊤)} (hn : IsUnit (n : Γ(Y, ⊤)))
  (hf : IsUnit f)

/-- The tautological root takes at a point of a geometric fibre the value `kummerRoot`. -/
theorem pointRingHom_kummerTautologicalRoot {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Y) (x : (Scheme.FiniteEtale.fiber s).obj (Scheme.kummerFiniteEtale hn hf)) :
    (Scheme.pointRingHom x.left).hom (kummerTautologicalRoot Y n f) = kummerRoot hn hf s x :=
  pointRingHom_appTop_ΓSpecIso_inv _ _ _

omit [NeZero n] in
/-- The tautological root is an `n`-th root of the pullback of `f`. -/
theorem kummerTautologicalRoot_pow :
    kummerTautologicalRoot Y n f ^ n = (Y.kummerCoverπ n f).appTop f := by
  have hr : (AdjoinRoot.root (X ^ n - C f) : Scheme.KummerAlgebra Y n f) ^ n =
      algebraMap Γ(Y, ⊤) (Scheme.KummerAlgebra Y n f) f := by
    have := AdjoinRoot.eval₂_root (X ^ n - C f)
    simpa [sub_eq_zero] using this
  let φ := CommRingCat.ofHom (algebraMap Γ(Y, ⊤) (Scheme.KummerAlgebra Y n f))
  let snd := pullback.snd Y.toSpecΓ (Spec.map φ)
  let ι := (Scheme.ΓSpecIso (CommRingCat.of (Scheme.KummerAlgebra Y n f))).inv
  have hnat : ι.hom (φ.hom f) = (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv.hom f) :=
    congr($(Scheme.ΓSpecIso_inv_naturality φ).hom f)
  have hcond : snd.appTop.hom ((Spec.map φ).appTop.hom ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv.hom f)) =
      (Y.kummerCoverπ n f).appTop.hom (Y.toSpecΓ.appTop.hom ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv.hom f)) :=
    (congrArg (fun g => (Scheme.Hom.appTop g).hom ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv.hom f))
      (pullback.condition (f := Y.toSpecΓ) (g := Spec.map φ))).symm
  have hiso : Y.toSpecΓ.appTop.hom ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv.hom f) = f := by
    rw [Scheme.toSpecΓ_appTop]
    exact Iso.inv_hom_id_apply _ _
  calc kummerTautologicalRoot Y n f ^ n = (snd.appTop.hom (ι.hom (AdjoinRoot.root _))) ^ n := rfl
    _ = snd.appTop.hom (ι.hom (AdjoinRoot.root (X ^ n - C f) ^ n)) :=
        ((congrArg snd.appTop.hom (map_pow ι.hom _ n)).trans (map_pow snd.appTop.hom _ n)).symm
    _ = snd.appTop.hom (ι.hom (φ.hom f)) := congrArg (fun z => snd.appTop.hom (ι.hom z)) hr
    _ = (Y.kummerCoverπ n f).appTop.hom f :=
        (congrArg snd.appTop.hom hnat).trans (hcond.trans
          (congrArg (Y.kummerCoverπ n f).appTop.hom hiso))

/-- The fibre product of the Kummer cover with itself, as a finite étale `Y`-scheme. -/
def kummerSquare : Y.FiniteEtale :=
  have : IsFinite (Scheme.kummerFiniteEtale hn hf).obj.hom := (Scheme.kummerFiniteEtale hn hf).property
  have : Etale (Scheme.kummerFiniteEtale hn hf).obj.hom := (Scheme.kummerFiniteEtale hn hf).obj.prop
  ⟨MorphismProperty.Over.mk ⊤ (pullback.fst (Scheme.kummerFiniteEtale hn hf).obj.hom
      (Scheme.kummerFiniteEtale hn hf).obj.hom ≫ (Scheme.kummerFiniteEtale hn hf).obj.hom)
      inferInstance,
    inferInstanceAs (IsFinite (pullback.fst (Scheme.kummerFiniteEtale hn hf).obj.hom
      (Scheme.kummerFiniteEtale hn hf).obj.hom ≫ (Scheme.kummerFiniteEtale hn hf).obj.hom))⟩

/-- The first projection of the fibre product. -/
def kummerSquareFst : kummerSquare hn hf ⟶ Scheme.kummerFiniteEtale hn hf :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk (pullback.fst _ _) rfl)

/-- The second projection of the fibre product. -/
def kummerSquareSnd : kummerSquare hn hf ⟶ Scheme.kummerFiniteEtale hn hf :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk (pullback.snd _ _) pullback.condition.symm)

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ Y}

/-- The point of the fibre product with given projections. -/
def kummerSquarePoint (x₁ x₂ : (Scheme.FiniteEtale.fiber s).obj (Scheme.kummerFiniteEtale hn hf)) :
    (Scheme.FiniteEtale.fiber s).obj (kummerSquare hn hf) :=
  Scheme.FiniteEtale.fiberMk s _ (pullback.lift x₁.left x₂.left
    ((Scheme.FiniteEtale.fiber_left_comp s x₁).trans (Scheme.FiniteEtale.fiber_left_comp s x₂).symm))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      (Scheme.FiniteEtale.fiber_left_comp s x₁)))

theorem fiber_map_kummerSquareFst (x₁ x₂ : (Scheme.FiniteEtale.fiber s).obj
    (Scheme.kummerFiniteEtale hn hf)) :
    (Scheme.FiniteEtale.fiber s).map (kummerSquareFst hn hf) (kummerSquarePoint hn hf x₁ x₂) = x₁ :=
  Scheme.FiniteEtale.fiber_ext s (pullback.lift_fst _ _ _)

theorem fiber_map_kummerSquareSnd (x₁ x₂ : (Scheme.FiniteEtale.fiber s).obj
    (Scheme.kummerFiniteEtale hn hf)) :
    (Scheme.FiniteEtale.fiber s).map (kummerSquareSnd hn hf) (kummerSquarePoint hn hf x₁ x₂) = x₂ :=
  Scheme.FiniteEtale.fiber_ext s (pullback.lift_snd _ _ _)

end KummerSquare

section KummerRatio

/-- The value at a point of a pulled back function. -/
theorem pointRingHom_comp {X Z : Scheme.{u}} {Ω : Type u} [Field Ω] (g : Spec (.of Ω) ⟶ X)
    (h : X ⟶ Z) : Scheme.pointRingHom (g ≫ h) = h.appTop ≫ Scheme.pointRingHom g := by
  rw [pointRingHom_eq, pointRingHom_eq]
  rfl

variable {Y : Scheme.{u}} (n : ℕ) [NeZero n] {f : Γ(Y, ⊤)} (hf : IsUnit f)

/-- The ratio `u₂ / u₁ = u₂ u₁ ^ (n - 1) / f` of the two tautological roots on the fibre product of
the Kummer cover with itself. -/
def kummerRatio : Γ(pullback (Y.kummerCoverπ n f) (Y.kummerCoverπ n f), ⊤) :=
  Scheme.Hom.appTop (pullback.snd (Y.kummerCoverπ n f) (Y.kummerCoverπ n f))
      (kummerTautologicalRoot Y n f) *
    Scheme.Hom.appTop (pullback.fst (Y.kummerCoverπ n f) (Y.kummerCoverπ n f))
      (kummerTautologicalRoot Y n f) ^ (n - 1) *
      Scheme.Hom.appTop (pullback.fst (Y.kummerCoverπ n f) (Y.kummerCoverπ n f) ≫
        Y.kummerCoverπ n f) (↑hf.unit⁻¹ : Γ(Y, ⊤))

/-- The ratio of the tautological roots is an `n`-th root of unity. -/
theorem kummerRatio_pow : kummerRatio n hf ^ n = 1 := by
  set F := (pullback.fst (Y.kummerCoverπ n f) (Y.kummerCoverπ n f) ≫ Y.kummerCoverπ n f).appTop f
  set c := (pullback.fst (Y.kummerCoverπ n f) (Y.kummerCoverπ n f) ≫
    Y.kummerCoverπ n f).appTop (↑hf.unit⁻¹ : Γ(Y, ⊤))
  have hu₁ : ((pullback.fst (Y.kummerCoverπ n f) (Y.kummerCoverπ n f)).appTop
      (kummerTautologicalRoot Y n f)) ^ n = F := by
    rw [← map_pow, kummerTautologicalRoot_pow]
    rfl
  have hu₂ : ((pullback.snd (Y.kummerCoverπ n f) (Y.kummerCoverπ n f)).appTop
      (kummerTautologicalRoot Y n f)) ^ n = F := by
    rw [← map_pow, kummerTautologicalRoot_pow]
    exact congr($(pullback.condition (f := Y.kummerCoverπ n f) (g := Y.kummerCoverπ n f)).appTop
      f).symm
  have hFc : F * c = 1 := by
    simp only [F, c]
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.one_le)
  calc kummerRatio n hf ^ n
      = (Scheme.Hom.appTop (pullback.snd (Y.kummerCoverπ n f) (Y.kummerCoverπ n f))
            (kummerTautologicalRoot Y n f)) ^ n *
          ((Scheme.Hom.appTop (pullback.fst (Y.kummerCoverπ n f) (Y.kummerCoverπ n f))
            (kummerTautologicalRoot Y n f)) ^ n) ^ (n - 1) * c ^ n := by
        rw [kummerRatio, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (n - 1) n]
    _ = F ^ (n - 1 + 1) * c ^ n := by rw [hu₁, hu₂, pow_succ, mul_comm (F ^ (n - 1)) F]
    _ = 1 := by rw [hn1, ← mul_pow, hFc, one_pow]

/-- The value of the ratio at a point of the fibre product of the Kummer cover with itself. -/
theorem pointRingHom_kummerRatio_eq {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ Y)
    (g : Spec (.of Ω) ⟶ pullback (Y.kummerCoverπ n f) (Y.kummerCoverπ n f))
    (hg : g ≫ pullback.fst (Y.kummerCoverπ n f) (Y.kummerCoverπ n f) ≫ Y.kummerCoverπ n f = s) :
    (Scheme.pointRingHom g).hom (kummerRatio n hf) =
      (Scheme.pointRingHom (g ≫ pullback.snd _ _)).hom (kummerTautologicalRoot Y n f) /
        (Scheme.pointRingHom (g ≫ pullback.fst _ _)).hom (kummerTautologicalRoot Y n f) := by
  set w₁ := (Scheme.pointRingHom (g ≫ pullback.fst (Y.kummerCoverπ n f)
    (Y.kummerCoverπ n f))).hom (kummerTautologicalRoot Y n f)
  set w₂ := (Scheme.pointRingHom (g ≫ pullback.snd (Y.kummerCoverπ n f)
    (Y.kummerCoverπ n f))).hom (kummerTautologicalRoot Y n f)
  have hf' : (Scheme.pointRingHom s).hom f = w₁ ^ n := by
    rw [← map_pow, kummerTautologicalRoot_pow, ← hg, ← Category.assoc]
    exact congr($(pointRingHom_comp (g ≫ pullback.fst (Y.kummerCoverπ n f) (Y.kummerCoverπ n f))
      (Y.kummerCoverπ n f)).hom f)
  have hw₁ : w₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (NeZero.ne n)] at hf'
    exact (hf.map (Scheme.pointRingHom s).hom).ne_zero hf'
  have h₁ : (Scheme.pointRingHom g).hom (Scheme.Hom.appTop (pullback.fst (Y.kummerCoverπ n f)
      (Y.kummerCoverπ n f)) (kummerTautologicalRoot Y n f)) = w₁ :=
    congr($(pointRingHom_comp g (pullback.fst (Y.kummerCoverπ n f)
      (Y.kummerCoverπ n f))).hom (kummerTautologicalRoot Y n f)).symm
  have h₂ : (Scheme.pointRingHom g).hom (Scheme.Hom.appTop (pullback.snd (Y.kummerCoverπ n f)
      (Y.kummerCoverπ n f)) (kummerTautologicalRoot Y n f)) = w₂ :=
    congr($(pointRingHom_comp g (pullback.snd (Y.kummerCoverπ n f)
      (Y.kummerCoverπ n f))).hom (kummerTautologicalRoot Y n f)).symm
  have hc : (Scheme.pointRingHom g).hom (Scheme.Hom.appTop (pullback.fst (Y.kummerCoverπ n f)
      (Y.kummerCoverπ n f) ≫ Y.kummerCoverπ n f) (↑hf.unit⁻¹ : Γ(Y, ⊤))) = (w₁ ^ n)⁻¹ := by
    have := congr($(pointRingHom_comp g (pullback.fst (Y.kummerCoverπ n f) (Y.kummerCoverπ n f) ≫
      Y.kummerCoverπ n f)).hom (↑hf.unit⁻¹ : Γ(Y, ⊤)))
    rw [hg] at this
    rw [← hf']
    exact this.symm.trans ((map_units_inv (Scheme.pointRingHom s).hom hf.unit).trans
      (by rw [IsUnit.unit_spec]))
  rw [kummerRatio, map_mul, map_mul, map_pow, h₁, h₂, hc]
  field_simp
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (NeZero.one_le)]

variable {n} (hn : IsUnit (n : Γ(Y, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ Y}

/-- At a point of the fibre product, the ratio takes the value of the ratio of the two Kummer
roots. -/
theorem pointRingHom_kummerRatio (q : (Scheme.FiniteEtale.fiber s).obj (kummerSquare hn hf)) :
    (Scheme.pointRingHom q.left).hom (kummerRatio n hf) =
      kummerRoot hn hf s ((Scheme.FiniteEtale.fiber s).map (kummerSquareSnd hn hf) q) /
        kummerRoot hn hf s ((Scheme.FiniteEtale.fiber s).map (kummerSquareFst hn hf) q) :=
  (pointRingHom_kummerRatio_eq n hf s q.left (Scheme.FiniteEtale.fiber_left_comp s q)).trans
    (congrArg₂ (· / ·)
      (pointRingHom_kummerTautologicalRoot hn hf s
        ((Scheme.FiniteEtale.fiber s).map (kummerSquareSnd hn hf) q))
      (pointRingHom_kummerTautologicalRoot hn hf s
        ((Scheme.FiniteEtale.fiber s).map (kummerSquareFst hn hf) q)))

end KummerRatio

section RootsOfUnityCover

variable (k : Type u) [Field k] (n : ℕ) [NeZero n] (hn : ¬ ringChar k ∣ n)

omit [NeZero n] in
include hn in
theorem natCast_isUnit_of_not_dvd : IsUnit (n : k) :=
  IsUnit.mk0 _ fun h => hn ((CharP.cast_eq_zero_iff k (ringChar k) n).mp h)

/-- The finite étale `k`-algebra `k[z] / (z ^ n - 1)` of the `n`-th roots of unity. -/
def rootsOfUnityAlgebra : Scheme.FiniteEtale.FiniteEtaleAlgebra k :=
  ⟨CommAlgCat.of k (AdjoinRoot (X ^ n - C (1 : k))),
    (monic_X_pow_sub_C (1 : k) (NeZero.ne n)).finite_adjoinRoot,
    AdjoinRoot.etale_X_pow_sub_C (NeZero.ne n) (natCast_isUnit_of_not_dvd k n hn) isUnit_one⟩

/-- A morphism to the spectrum of a ring through its ring of global sections. -/
theorem eq_toSpecΓ_comp_specMap {T : Scheme.{u}} {R : CommRingCat.{u}} (h : T ⟶ Spec R) :
    h = T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ h.appTop) := by
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

/-- The ring map of a point composed with the spectrum of a ring map. -/
theorem spec_preimage_comp_specMap {T : Scheme.{u}} {R S : CommRingCat.{u}}
    (g : Spec S ⟶ T) (h : T ⟶ Spec R) (φ : R ⟶ Γ(T, ⊤)) (hh : h = T.toSpecΓ ≫ Spec.map φ) :
    Spec.preimage (g ≫ h) = φ ≫ Spec.preimage (g ≫ T.toSpecΓ) := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, hh, Category.assoc]

variable {k n}

local notation "Kn" => Scheme.kummerFiniteEtale (gmNatCast_isUnit k hn) (gmCoordinate_isUnit k)

/-- The constants of the fibre product of the Kummer cover with itself. -/
abbrev kummerSquareConstants : k →+* Γ(pullback ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))
    ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k)), ⊤) :=
  (Scheme.Hom.appTop (pullback.fst ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))
    ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k)) ≫
      (gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))).hom.comp (gmConstantHom k)

theorem kummerRatio_eval₂ : (X ^ n - C (1 : k)).eval₂ (kummerSquareConstants (n := n))
    (kummerRatio n (gmCoordinate_isUnit k)) = 0 := by
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_one, kummerRatio_pow, sub_self]

/-- The ratio of the tautological roots as a ring map from `k[z] / (z ^ n - 1)`. -/
def kummerRatioHom : AdjoinRoot (X ^ n - C (1 : k)) →+* Γ(pullback ((gmOpen k : Scheme.{u}).kummerCoverπ n
    (gmCoordinate k)) ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k)), ⊤) :=
  AdjoinRoot.lift (kummerSquareConstants (n := n)) (kummerRatio n (gmCoordinate_isUnit k))
    kummerRatio_eval₂

theorem kummerRatioMap_condition :
    (pullback.fst ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))
        ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k)) ≫
          (gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k)) ≫ gmStructure k =
      (Scheme.toSpecΓ (pullback ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))
          ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))) ≫
        Spec.map (CommRingCat.ofHom (kummerRatioHom (k := k) (n := n)))) ≫
          (rootsOfUnityAlgebra k n hn).specHom := by
  have key : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop
      ((pullback.fst ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))
        ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k)) ≫
          (gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k)) ≫ gmStructure k) =
      CommRingCat.ofHom (kummerSquareConstants (k := k) (n := n)) := rfl
  have key2 : CommRingCat.ofHom (kummerSquareConstants (k := k) (n := n)) =
      CommRingCat.ofHom ((kummerRatioHom (k := k) (n := n)).comp
        (algebraMap k (AdjoinRoot (X ^ n - C (1 : k))))) := by
    congr 1
    rw [AdjoinRoot.algebraMap_eq]
    ext c
    exact (AdjoinRoot.lift_of (kummerRatio_eval₂ (k := k) (n := n))).symm
  refine (eq_toSpecΓ_comp_specMap _).trans ?_
  rw [key, key2, CommRingCat.ofHom_comp, Spec.map_comp]
  exact (Category.assoc _ _ _).symm

/-- The morphism from the fibre product of the Kummer cover with itself to the constant cover of
the `n`-th roots of unity given by the ratio of the two tautological roots. -/
def kummerRatioMap : kummerSquare (gmNatCast_isUnit k hn) (gmCoordinate_isUnit k) ⟶
    Scheme.FiniteEtale.constantCover (gmStructure k) (rootsOfUnityAlgebra k n hn) :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))
        ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k)) ≫
          (gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))
      (Scheme.toSpecΓ (pullback ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))
          ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))) ≫
        Spec.map (CommRingCat.ofHom (kummerRatioHom (k := k) (n := n))))
      (kummerRatioMap_condition hn))
    (pullback.lift_fst _ _ _))

end RootsOfUnityCover

section RatioInvariance

variable {k : Type u} [Field k] {n : ℕ} [NeZero n] (hn : ¬ ringChar k ∣ n)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ gmOpen k}

/-- The fibre of the ratio map: the root of unity attached to a point of the fibre product is the
value of the ratio of the tautological roots. -/
theorem fiberConstantCoverEquiv_kummerRatioMap
    (q : (Scheme.FiniteEtale.fiber s).obj (kummerSquare (gmNatCast_isUnit k hn)
      (gmCoordinate_isUnit k))) :
    (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) s (rootsOfUnityAlgebra k n hn)
        ((Scheme.FiniteEtale.fiber s).map (kummerRatioMap hn) q)).1 (AdjoinRoot.root _) =
      (Scheme.pointRingHom q.left).hom (kummerRatio n (gmCoordinate_isUnit k)) := by
  have hmor : ((Scheme.FiniteEtale.fiber s).map (kummerRatioMap hn) q).left ≫
      pullback.snd (gmStructure k) (rootsOfUnityAlgebra k n hn).specHom =
      q.left ≫ (Scheme.toSpecΓ (pullback ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))
          ((gmOpen k : Scheme.{u}).kummerCoverπ n (gmCoordinate k))) ≫
        Spec.map (CommRingCat.ofHom (kummerRatioHom (k := k) (n := n)))) :=
    (Category.assoc _ _ _).trans (congrArg (q.left ≫ ·) (pullback.lift_snd _ _ _))
  exact (congrArg (fun g => (Spec.preimage g).hom (AdjoinRoot.root _)) hmor).trans
    ((congrArg (fun ψ => ψ.hom (AdjoinRoot.root (X ^ n - C (1 : k))))
      (spec_preimage_comp_specMap q.left _ (CommRingCat.ofHom (kummerRatioHom (k := k) (n := n)))
        rfl)).trans
      (congrArg (Scheme.pointRingHom q.left).hom
        (AdjoinRoot.lift_root (kummerRatio_eval₂ (k := k) (n := n)))))

/-- **The geometric part preserves the ratios of the Kummer roots.** An element of `π₁(𝔾_m)` acting
trivially on the constant covers multiplies all the roots of a Kummer cover by the same factor. -/
theorem kummerRoot_div_smul_of_mem_coverKernel
    (g : Aut (Scheme.FiniteEtale.fiber s))
    (hg : g ∈ coverKernel s (fun E => ∃ A, E = Scheme.FiniteEtale.constantCover (gmStructure k) A))
    (x₁ x₂ : (Scheme.FiniteEtale.fiber s).obj (gmKummerCover k n hn)) :
    kummerRoot (gmNatCast_isUnit k hn) (gmCoordinate_isUnit k) s (g • x₂) /
        kummerRoot (gmNatCast_isUnit k hn) (gmCoordinate_isUnit k) s (g • x₁) =
      kummerRoot (gmNatCast_isUnit k hn) (gmCoordinate_isUnit k) s x₂ /
        kummerRoot (gmNatCast_isUnit k hn) (gmCoordinate_isUnit k) s x₁ := by
  set q := kummerSquarePoint (gmNatCast_isUnit k hn) (gmCoordinate_isUnit k) x₁ x₂
  have hR : (Scheme.FiniteEtale.fiber s).map (kummerRatioMap hn) (g • q) =
      (Scheme.FiniteEtale.fiber s).map (kummerRatioMap hn) q := by
    rw [← PreGaloisCategory.mulAction_naturality]
    exact hg _ ⟨_, rfl⟩ _
  have h := congrArg (fun y => (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) s
    (rootsOfUnityAlgebra k n hn) y).1 (AdjoinRoot.root _)) hR
  simp only at h
  rw [fiberConstantCoverEquiv_kummerRatioMap, fiberConstantCoverEquiv_kummerRatioMap,
    pointRingHom_kummerRatio, pointRingHom_kummerRatio, ← PreGaloisCategory.mulAction_naturality,
    ← PreGaloisCategory.mulAction_naturality] at h
  have hfst : (Scheme.FiniteEtale.fiber s).map (kummerSquareFst (gmNatCast_isUnit k hn)
      (gmCoordinate_isUnit k)) q = x₁ := fiber_map_kummerSquareFst _ _ x₁ x₂
  have hsnd : (Scheme.FiniteEtale.fiber s).map (kummerSquareSnd (gmNatCast_isUnit k hn)
      (gmCoordinate_isUnit k)) q = x₂ := fiber_map_kummerSquareSnd _ _ x₁ x₂
  simp only [hfst, hsnd] at h
  exact h

end RatioInvariance

section KummerPow

variable {Y : Scheme.{u}} (n m : ℕ) (f : Γ(Y, ⊤))

theorem kummerPow_eval₂ : (X ^ n - C f).eval₂ (AdjoinRoot.of (X ^ (n * m) - C f))
    (AdjoinRoot.root (X ^ (n * m) - C f) ^ m) = 0 := by
  have hr := AdjoinRoot.eval₂_root (X ^ (n * m) - C f)
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hr ⊢
  rw [← pow_mul, mul_comm m n, hr]

/-- The map `Γ(Y)[u]/(u ^ n - f) → Γ(Y)[u]/(u ^ (n m) - f)`, `u ↦ u ^ m`. -/
def kummerPowAlgebraHom : Scheme.KummerAlgebra Y n f →+* Scheme.KummerAlgebra Y (n * m) f :=
  AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.root _ ^ m) (kummerPow_eval₂ n m f)

theorem kummerPowAlgebraHom_comp_algebraMap :
    CommRingCat.ofHom (algebraMap Γ(Y, ⊤) (Scheme.KummerAlgebra Y n f)) ≫
        CommRingCat.ofHom (kummerPowAlgebraHom n m f) =
      CommRingCat.ofHom (algebraMap Γ(Y, ⊤) (Scheme.KummerAlgebra Y (n * m) f)) := by
  ext a
  change kummerPowAlgebraHom n m f (AdjoinRoot.of _ a) = AdjoinRoot.of _ a
  rw [kummerPowAlgebraHom, AdjoinRoot.lift_of]

/-- The map of Kummer schemes `u ↦ u ^ m` from the `n m`-th roots to the `n`-th roots of `f`. -/
def kummerPowSchemeMap : Y.kummerCover (n * m) f ⟶ Y.kummerCover n f :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (kummerPowAlgebraHom n m f))) (by
      rw [Category.assoc, ← Spec.map_comp, kummerPowAlgebraHom_comp_algebraMap]
      exact pullback.condition)

variable {n m f} [NeZero n] [NeZero m] (hn : IsUnit (n : Γ(Y, ⊤))) (hnm : IsUnit ((n * m : ℕ) : Γ(Y, ⊤)))
  (hf : IsUnit f)

/-- The morphism of Kummer covers `u ↦ u ^ m`. -/
def kummerPowMap : Scheme.kummerFiniteEtale (n := n * m) hnm hf ⟶ Scheme.kummerFiniteEtale hn hf :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk (kummerPowSchemeMap n m f)
    (pullback.lift_fst _ _ _))

/-- The morphism `u ↦ u ^ m` raises the roots to the `m`-th power. -/
theorem kummerRoot_kummerPowMap {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (x : (Scheme.FiniteEtale.fiber s).obj (Scheme.kummerFiniteEtale (n := n * m) hnm hf)) :
    kummerRoot hn hf s ((Scheme.FiniteEtale.fiber s).map (kummerPowMap hn hnm hf) x) =
      kummerRoot hnm hf s x ^ m := by
  have hmor : ((Scheme.FiniteEtale.fiber s).map (kummerPowMap hn hnm hf) x).left ≫
      pullback.snd Y.toSpecΓ (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(Y, ⊤) (Scheme.KummerAlgebra Y n f)))) =
      (x.left ≫ pullback.snd _ _) ≫ Spec.map (CommRingCat.ofHom (kummerPowAlgebraHom n m f)) :=
    (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Category.assoc _ _ _).symm)
  have h2 : Spec.preimage ((x.left ≫ pullback.snd _ _) ≫
      Spec.map (CommRingCat.ofHom (kummerPowAlgebraHom n m f))) =
      CommRingCat.ofHom (kummerPowAlgebraHom n m f) ≫
        Spec.preimage (x.left ≫ pullback.snd Y.toSpecΓ (Spec.map (CommRingCat.ofHom
          (algebraMap Γ(Y, ⊤) (Scheme.KummerAlgebra Y (n * m) f))))) := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
  refine (congrArg (fun g => (Spec.preimage g).hom (AdjoinRoot.root _)) hmor).trans
    ((congrArg (fun ψ => ψ.hom (AdjoinRoot.root (X ^ n - C f))) h2).trans ?_)
  change (Spec.preimage (x.left ≫ pullback.snd _ _)).hom
    (kummerPowAlgebraHom n m f (AdjoinRoot.root _)) = _
  rw [kummerPowAlgebraHom, AdjoinRoot.lift_root, map_pow]
  rfl

end KummerPow

section Multipliers

variable {k : Type u} [Field k] (e : FourierEnd)
  (g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)))
  (hg : g ∈ coverKernel (gmEndPoint k e)
    (fun E => ∃ A, E = Scheme.FiniteEtale.constantCover (gmStructure k) A))

/-- The roots of the Kummer covers at an end are nonzero. -/
theorem gmKummerRoot_ne_zero {n : ℕ} [NeZero n] (hn : ¬ ringChar k ∣ n)
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj (gmKummerCover k n hn)) :
    gmKummerRoot k e n hn x ≠ 0 := by
  intro h0
  have := gmKummerRoot_pow k e n hn x
  rw [h0, zero_pow (NeZero.ne n)] at this
  exact (_root_.map_ne_zero _).mpr (zpow_ne_zero _ (endUniformizer_coe_ne_zero k e)) this.symm

/-- The fibre of a Kummer cover at an end is nonempty. -/
theorem nonempty_fiber_gmKummerCover {n : ℕ} [NeZero n] (hn : ¬ ringChar k ∣ n) :
    Nonempty ((Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj (gmKummerCover k n hn)) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) (endLineCoordinate k e))
    (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨x, -⟩ := exists_gmKummerRoot_eq k e n hn w hw
  exact ⟨x⟩

include hg in
/-- **The multiplier of a geometric element on a Kummer cover.** An element of `π₁(𝔾_m)` acting
trivially on the constant covers multiplies all the roots of the Kummer cover `u ^ n = x` at an end
by the same factor. -/
theorem exists_gmKummerRoot_smul_eq_mul {n : ℕ} [NeZero n] (hn : ¬ ringChar k ∣ n) :
    ∃ c : AlgebraicClosure (endGenericClosure k),
      ∀ x, gmKummerRoot k e n hn (g • x) = c * gmKummerRoot k e n hn x := by
  obtain ⟨x₀⟩ := nonempty_fiber_gmKummerCover e hn
  refine ⟨gmKummerRoot k e n hn (g • x₀) / gmKummerRoot k e n hn x₀, fun x => ?_⟩
  have h := kummerRoot_div_smul_of_mem_coverKernel hn g hg x₀ x
  have h0 := gmKummerRoot_ne_zero e hn x₀
  have h1 := gmKummerRoot_ne_zero e hn (g • x₀)
  change gmKummerRoot k e n hn (g • x) / gmKummerRoot k e n hn (g • x₀) =
    gmKummerRoot k e n hn x / gmKummerRoot k e n hn x₀ at h
  rw [div_eq_div_iff h1 h0] at h
  field_simp
  linear_combination h

/-- A multiplier is an `n`-th root of unity. -/
theorem multiplier_pow_eq_one {n : ℕ} [NeZero n] (hn : ¬ ringChar k ∣ n)
    (c : AlgebraicClosure (endGenericClosure k))
    (hc : ∀ x, gmKummerRoot k e n hn (g • x) = c * gmKummerRoot k e n hn x) : c ^ n = 1 := by
  obtain ⟨x₀⟩ := nonempty_fiber_gmKummerCover e hn
  have h := congrArg (· ^ n) (hc x₀)
  simp only [mul_pow, gmKummerRoot_pow] at h
  have h0 : (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k))
      (endLineCoordinate k e)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (zpow_ne_zero _ (endUniformizer_coe_ne_zero k e))
  exact (mul_eq_right₀ h0).mp h.symm

/-- The multipliers are compatible: the multiplier on `u ^ (n d) = x` raised to the power `d` is
the multiplier on `u ^ n = x`, through the morphism `u ↦ u ^ d`. -/
theorem multiplier_compat {n d : ℕ} [NeZero n] [NeZero d] (hn : ¬ ringChar k ∣ n)
    (hnd : ¬ ringChar k ∣ n * d) (c c' : AlgebraicClosure (endGenericClosure k))
    (hc : ∀ x, gmKummerRoot k e n hn (g • x) = c * gmKummerRoot k e n hn x)
    (hc' : ∀ x, gmKummerRoot k e (n * d) hnd (g • x) = c' * gmKummerRoot k e (n * d) hnd x) :
    c' ^ d = c := by
  obtain ⟨x⟩ := nonempty_fiber_gmKummerCover e hnd
  let φ := kummerPowMap (Y := gmOpen k) (n := n) (m := d) (gmNatCast_isUnit k hn)
    (gmNatCast_isUnit k hnd) (gmCoordinate_isUnit k)
  set y := (Scheme.FiniteEtale.fiber (gmEndPoint k e)).map φ x
  have hy : gmKummerRoot k e n hn y = gmKummerRoot k e (n * d) hnd x ^ d :=
    kummerRoot_kummerPowMap _ _ _ _ x
  have hgy : gmKummerRoot k e n hn (g • y) = (c' * gmKummerRoot k e (n * d) hnd x) ^ d := by
    rw [← hc', ← kummerRoot_kummerPowMap _ _ _ _ (g • x)]
    exact congrArg (gmKummerRoot k e n hn) (PreGaloisCategory.mulAction_naturality _ g φ x)
  have h0 := gmKummerRoot_ne_zero e hn y
  have h1 : c * gmKummerRoot k e n hn y = c' ^ d * gmKummerRoot k e n hn y :=
    calc c * gmKummerRoot k e n hn y = gmKummerRoot k e n hn (g • y) := (hc y).symm
      _ = (c' * gmKummerRoot k e (n * d) hnd x) ^ d := hgy
      _ = c' ^ d * gmKummerRoot k e n hn y := by rw [mul_pow, hy]
  exact (mul_right_cancel₀ h0 h1).symm

end Multipliers

section Inertia

/-- The components of a power of a compatible family of roots of unity. -/
theorem TameRoots.component_zpow {F : Type u} [Field F] {p : ℕ} (x : TameRoots F p) (z : ℤ)
    (n : TameIndex p) : (x ^ z).component n = x.component n ^ z := by
  unfold TameRoots.component
  rw [show (Subtype.val (p := fun y => y ∈ tameRootsSubgroup F p) (x ^ z)) =
      (Subtype.val (p := fun y => y ∈ tameRootsSubgroup F p) x) ^ z from
    SubgroupClass.coe_zpow (H := tameRootsSubgroup F p) x z, Pi.pow_apply,
    Units.val_zpow_eq_zpow_val]

variable {k : Type u} [Field k] [Finite k] (e : FourierEnd)
  (g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)))
  (hg : g ∈ coverKernel (gmEndPoint k e)
    (fun E => ∃ A, E = Scheme.FiniteEtale.constantCover (gmStructure k) A))

include hg in
/-- The multiplier of a geometric element on a Kummer cover is a constant root of unity. -/
theorem exists_unit_multiplier (n : TameIndex (ringChar k)) :
    ∃ ω : (endConstants k)ˣ, ω ^ n.1 = 1 ∧
      ∀ x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj
        (@gmKummerCover k _ n.1 ⟨n.2.1.ne'⟩ n.2.2),
        @gmKummerRoot k _ e n.1 ⟨n.2.1.ne'⟩ n.2.2 (g • x) =
          endClosureInclusion k ((ω : endConstants k) : endGenericClosure k) *
            @gmKummerRoot k _ e n.1 ⟨n.2.1.ne'⟩ n.2.2 x := by
  have : NeZero n.1 := ⟨n.2.1.ne'⟩
  obtain ⟨c, hc⟩ := exists_gmKummerRoot_smul_eq_mul e g hg (n := n.1) n.2.2
  have hcn := multiplier_pow_eq_one e g n.2.2 c hc
  obtain ⟨ω, hω, hωc⟩ := exists_mem_endConstants_of_eval₂_eq_zero k c (X ^ n.1 - C 1)
    (monic_X_pow_sub_C 1 (NeZero.ne n.1)) (by rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_one, hcn,
      sub_self])
  have hω0 : (⟨ω, hω⟩ : endConstants k) ≠ 0 := by
    intro h0
    have : c = 0 := by rw [← hωc, show ω = 0 from congrArg Subtype.val h0, map_zero]
    rw [this, zero_pow (NeZero.ne n.1)] at hcn
    exact zero_ne_one hcn
  refine ⟨Units.mk0 _ hω0, Units.ext (Subtype.ext ((endClosureInclusion k).injective ?_)),
    fun x => (hc x).trans (by rw [← hωc]; rfl)⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, SubmonoidClass.coe_pow, map_pow, hωc, hcn,
    Units.val_one, OneMemClass.coe_one, map_one]

include hg in
/-- The multipliers of a geometric element on the Kummer covers form a compatible family of roots
of unity in the constants. -/
theorem exists_tameRoots_multiplier :
    ∃ ζ : TameRoots (endConstants k) (ringChar k), ∀ (n : TameIndex (ringChar k))
      (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj
        (@gmKummerCover k _ n.1 ⟨n.2.1.ne'⟩ n.2.2)),
        @gmKummerRoot k _ e n.1 ⟨n.2.1.ne'⟩ n.2.2 (g • x) =
          endClosureInclusion k ((ζ.component n : endConstants k) : endGenericClosure k) *
            @gmKummerRoot k _ e n.1 ⟨n.2.1.ne'⟩ n.2.2 x := by
  choose ζ hζpow hζ using exists_unit_multiplier e g hg
  have hmem : ζ ∈ tameRootsSubgroup (endConstants k) (ringChar k) := by
    refine ⟨hζpow, fun n m hnm => ?_⟩
    obtain ⟨d, hd⟩ := hnm
    have : NeZero n.1 := ⟨n.2.1.ne'⟩
    have : NeZero d := ⟨by rintro rfl; exact m.2.1.ne' (by rw [hd, mul_zero])⟩
    have hdiv : m.1 / n.1 = d := by rw [hd, Nat.mul_div_cancel_left _ n.2.1]
    rw [hdiv]
    have hnd : ¬ ringChar k ∣ n.1 * d := hd ▸ m.2.2
    have hc' : ∀ x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj
        (gmKummerCover k (n.1 * d) hnd), gmKummerRoot k e (n.1 * d) hnd (g • x) =
          endClosureInclusion k ((ζ m : endConstants k) : endGenericClosure k) *
            gmKummerRoot k e (n.1 * d) hnd x := by
      obtain ⟨m, hm⟩ := m
      dsimp only at hd
      subst hd
      exact hζ ⟨n.1 * d, hm⟩
    have key := multiplier_compat e g n.2.2 hnd _ _ (hζ n) hc'
    refine Units.ext (Subtype.ext ((endClosureInclusion k).injective ?_))
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, map_pow, key]
  exact ⟨⟨ζ, hmem⟩, hζ⟩

omit [Finite k] in
/-- The local monodromy of an automorphism multiplying the roots of `t` by a compatible family of
roots of unity multiplies the roots of the Kummer covers at an end accordingly. -/
theorem gmKummerRoot_smul_of_component (ζ : TameRoots (endConstants k) (ringChar k))
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : ∀ (n : TameIndex (ringChar k)) (ϖ : endGenericClosure k), ϖ ^ n.1 =
      algebraMap (endField k) (endGenericClosure k) ((endUniformizer k .zero : endRing k) :
        endField k) → σ ϖ = ((ζ ^ e.coordinateExponent).component n : endGenericClosure k) * ϖ)
    (n : TameIndex (ringChar k))
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj
      (@gmKummerCover k _ n.1 ⟨n.2.1.ne'⟩ n.2.2)) :
    @gmKummerRoot k _ e n.1 ⟨n.2.1.ne'⟩ n.2.2 (gmLocalMonodromy k e σ • x) =
      endClosureInclusion k ((ζ.component n : endConstants k) : endGenericClosure k) *
        @gmKummerRoot k _ e n.1 ⟨n.2.1.ne'⟩ n.2.2 x := by
  have : NeZero n.1 := ⟨n.2.1.ne'⟩
  rw [gmKummerRoot_smul]
  obtain ⟨ϖ', -, hϖ'⟩ :=
    exists_mem_endTameField_of_pow_eq k e n.1 n.2.2 _ (gmKummerRoot_pow k e n.1 n.2.2 x)
  have hεε : e.coordinateExponent * e.coordinateExponent = 1 :=
    FourierEnd.coordinateExponent_mul_self e
  have hpow : ϖ' ^ n.1 = algebraMap (endField k) (endGenericClosure k) (endLineCoordinate k e) := by
    apply (endClosureInclusion k).injective
    rw [map_pow, hϖ', gmKummerRoot_pow, endClosureInclusion,
      algebraMap_algebraicClosure_eq (endField k) (endGenericClosure k)]
    rfl
  have hϖ : (ϖ' ^ e.coordinateExponent) ^ n.1 = algebraMap (endField k) (endGenericClosure k)
      ((endUniformizer k .zero : endRing k) : endField k) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hpow, endLineCoordinate,
      ← map_zpow₀, ← zpow_mul, hεε, zpow_one]
    rfl
  have h1 := hσ n (ϖ' ^ e.coordinateExponent) hϖ
  rw [TameRoots.component_zpow] at h1
  have hyy : (ϖ' ^ e.coordinateExponent) ^ e.coordinateExponent = ϖ' := by
    rw [← zpow_mul, hεε, zpow_one]
  have hc : ((ζ.component n ^ e.coordinateExponent : endConstants k) : endGenericClosure k) =
      ((ζ.component n : endConstants k) : endGenericClosure k) ^ e.coordinateExponent := rfl
  have h2 : σ ϖ' = ((ζ.component n : endConstants k) : endGenericClosure k) * ϖ' := by
    calc σ ϖ' = σ ((ϖ' ^ e.coordinateExponent) ^ e.coordinateExponent) := by rw [hyy]
      _ = (σ (ϖ' ^ e.coordinateExponent)) ^ e.coordinateExponent := map_zpow₀ _ _ _
      _ = ((ζ.component n : endConstants k) : endGenericClosure k) * ϖ' := by
          rw [h1, mul_zpow, hyy, hc, ← zpow_mul, hεε, zpow_one]
  rw [← hϖ', endClosureInclusion, fieldGaloisLift_algebraMap, h2, map_mul]

/-- An inertia element realizing a compatible family of roots of unity on the roots of `t`. -/
theorem exists_inertia_component (hlti : LocalTameInertiaQuotientStatement.{u})
    (ζ : TameRoots (endConstants k) (ringChar k)) :
    ∃ σ ∈ (endUnramifiedField k).fixingSubgroup,
      ∀ (n : TameIndex (ringChar k)) (ϖ : endGenericClosure k), ϖ ^ n.1 =
        algebraMap (endField k) (endGenericClosure k) ((endUniformizer k .zero : endRing k) :
          endField k) → σ ϖ = (ζ.component n : endGenericClosure k) * ϖ := by
  obtain ⟨θ, hθ, -⟩ := (hlti k).1
  obtain ⟨q, hq⟩ := θ.surjective ζ
  obtain ⟨σ', rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨completionRestriction k σ', ?_, fun n ϖ hϖ => (hθ σ' n ϖ hϖ).trans (by rw [hq])⟩
  rw [← (henselianCompletionRamification k).1]
  exact Subgroup.mem_map_of_mem _ σ'.2

include hg in
/-- **(B2), the Kummer part of the surjectivity.** Over a finite field, assuming the tame quotient
of inertia (`LocalTameInertiaQuotientStatement`), every element `g` of `π₁(𝔾_m)` acting trivially
on the constant covers agrees, on the Kummer and constant covers, with the local monodromy of an
inertia element `σ`: `g` multiplies the roots of the Kummer covers by a compatible family of roots
of unity, which is realized by an element of inertia. -/
theorem exists_inertia_kummer (hlti : LocalTameInertiaQuotientStatement.{u}) :
    ∃ σ ∈ (endUnramifiedField k).fixingSubgroup,
      g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e) (IsKummerOrConstantCover k) := by
  obtain ⟨ζ, hζ⟩ := exists_tameRoots_multiplier e g hg
  obtain ⟨σ, hσI, hσ⟩ := exists_inertia_component hlti (ζ ^ e.coordinateExponent)
  refine ⟨σ, hσI, ?_⟩
  have hfix : ∀ c ∈ endConstants k, σ c = c := fun c hc =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσI c (endConstants_le_endUnramifiedField k c hc)
  rintro E (⟨n, hn0, hn, rfl⟩ | ⟨A, rfl⟩) x
  · rw [mul_smul, inv_smul_eq_iff]
    apply gmKummerRoot_injective k e n hn
    exact (gmKummerRoot_smul_of_component e ζ σ hσ ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), hn⟩ x).trans
      (hζ ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), hn⟩ x).symm
  · rw [mul_smul]
    exact (congrArg (g⁻¹ • ·) (gmLocalMonodromy_smul_constantCover k e σ hfix A x)).trans
      (((coverKernel (gmEndPoint k e) _).inv_mem hg) _ ⟨A, rfl⟩ x)

end Inertia

section Final

variable {k : Type u} [Field k] [Finite k]

/-- **(B), surjectivity on the Kummer and constant covers.** Over a finite field, assuming the tame
quotient of inertia, every element of `π₁(𝔾_m)` at the geometric point of an end agrees, on the
Kummer and constant covers, with the local monodromy of some `σ`: first on the constant covers
(`exists_gmLocalMonodromy_constantCover`), then, for the quotient, on the Kummer covers through an
element of inertia (`exists_inertia_kummer`). -/
theorem exists_gmLocalMonodromy_kummerOrConstant (hlti : LocalTameInertiaQuotientStatement.{u})
    (e : FourierEnd) (g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e))) :
    ∃ σ, g⁻¹ * gmLocalMonodromy k e σ ∈
      coverKernel (gmEndPoint k e) (IsKummerOrConstantCover k) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_gmLocalMonodromy_constantCover e g
  have hg₁ : (gmLocalMonodromy k e σ₀)⁻¹ * g ∈ coverKernel (gmEndPoint k e)
      (fun E => ∃ A, E = Scheme.FiniteEtale.constantCover (gmStructure k) A) := by
    have := (coverKernel (gmEndPoint k e) _).inv_mem hσ₀
    rwa [mul_inv_rev, inv_inv] at this
  obtain ⟨σ₁, -, hσ₁⟩ := exists_inertia_kummer e _ hg₁ hlti
  refine ⟨σ₀ * σ₁, ?_⟩
  have : g⁻¹ * gmLocalMonodromy k e (σ₀ * σ₁) =
      ((gmLocalMonodromy k e σ₀)⁻¹ * g)⁻¹ * gmLocalMonodromy k e σ₁ := by
    rw [map_mul]
    group
  rw [this]
  exact hσ₁

end Final

/-- **The tame comparison for the punctured line, conditionally** (Laumon, Lemme (2.2.2.1)). The
geometric cofinality of the Kummer covers (`GeometricTameKummerCofinalityStatement`) and the tame
quotient of inertia of `k((t))` (`LocalTameInertiaQuotientStatement`) imply
`TamePuncturedLineEquivalenceStatement`. -/
theorem tamePuncturedLineEquivalence_of_cofinality_of_localTameInertia
    (hcof : GeometricTameKummerCofinalityStatement.{u})
    (hlti : LocalTameInertiaQuotientStatement.{u}) :
    TamePuncturedLineEquivalenceStatement.{u} :=
  tamePuncturedLineEquivalence_of (fun _ _ _ e => coverKernel_kummerOrConstant_le_tame hcof e)
    (fun _ _ _ e g => exists_gmLocalMonodromy_kummerOrConstant hlti e g)

end Langlands.Henniart.Laumon
