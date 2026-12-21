import Langlands.Endoscopy.Weighted.ScalarCharacter
import Langlands.Endoscopy.Weighted.RationalKostant
import Langlands.GroupScheme.Rational.GaloisCompatiblePinningTower
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # Galois compatibility of extended simple root vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ScalarPinning

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open scoped CategoryTheory.MonObj TensorProduct

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 140000
set_option maxRecDepth 12000

private theorem map_comp {L : Type u} [Field L] {X Y Z : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom X.X.hom] [IsAffineHom Y.X.hom] [IsAffineHom Z.X.hom]
    (f : X ≅ Y) (g : X ≅ Z) (d : Y ≅ Z) (hd : d.hom = f.inv ≫ g.hom)
    (y : Additive (lieKernel Y L)) :
    Lie.targetMapLinear d.hom L y = Lie.targetMapLinear g.hom L (Lie.targetMapLinear f.inv L y) := by
  rw [hd, Lie.targetMapLinear_comp, LinearMap.comp_apply]

section Fields
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  (K L : Type u) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [Algebra E L] [IsScalarTower F E L] [IsScalarTower F K L]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "GE" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) G
local notation "GKL" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap K L)) (GK)
local notation "GEL" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap E L)) (GE)

private theorem groupIso_apply (y : Additive (lieKernel (GEL) L)) :
    Lie.targetMapLinear (groupIso (E := E) K L G).hom L y =
      Lie.targetMapLinear (groupTowerIso F K L G).hom L
        (Lie.targetMapLinear (groupTowerIso F E L G).inv L y) :=
  map_comp (groupTowerIso F E L G) (groupTowerIso F K L G) (groupIso (E := E) K L G) rfl y

private theorem kernel_inv (y : Additive (lieKernel (GKL) L)) :
    Lie.kernelBaseChangeLinearEquiv F L G L (Lie.targetMapLinear (groupTowerIso F K L G).inv L y) =
    Lie.kernelBaseChangeLinearEquiv F K G L (Lie.kernelBaseChangeLinearEquiv K L (GK) L y) := by
  refine (Lie.kernelBaseChange_groupTowerIso F K L G _).symm.trans ?_
  exact congrArg (fun z => Lie.kernelBaseChangeLinearEquiv F K G L
    (Lie.kernelBaseChangeLinearEquiv K L (GK) L z)) (Lie.targetMapLinear_inv_hom (groupTowerIso F K L G) L y)

/-- Comparing the two pullbacks of the group does not change the underlying
point over the dual numbers with coefficients in the common field. -/
theorem kernel_groupIso (y : Additive (lieKernel (GEL) L)) :
    Lie.kernelBaseChangeLinearEquiv F K G L (Lie.kernelBaseChangeLinearEquiv K L (GK) L
      (Lie.targetMapLinear (groupIso (E := E) K L G).hom L y)) =
    Lie.kernelBaseChangeLinearEquiv F E G L (Lie.kernelBaseChangeLinearEquiv E L (GE) L y) := by
  refine (congrArg (fun z => Lie.kernelBaseChangeLinearEquiv F K G L
    (Lie.kernelBaseChangeLinearEquiv K L (GK) L z)) (groupIso_apply K L G y)).trans ?_
  exact (Lie.kernelBaseChange_groupTowerIso F K L G _).trans (kernel_inv E L G y)

variable [LocallyOfFiniteType G.X.hom]

/-- Extend a tangent vector and express it in the other pullback. -/
def extendVector (x : Additive (lieKernel (GE) E)) : Additive (lieKernel (GKL) L) :=
  Lie.targetMapLinear (groupIso (E := E) K L G).hom L
    (Lie.schemeScalarExtension (K := L) (GE) (1 ⊗ₜ[E] x))

theorem kernel_extendVector (x : Additive (lieKernel (GE) E)) :
    Lie.kernelBaseChangeLinearEquiv F K G L (Lie.kernelBaseChangeLinearEquiv K L (GK) L
      (extendVector K L G x)) =
    lieKernelMapLinear G ((Algebra.ofId E L).restrictScalars F)
      (Lie.kernelBaseChangeLinearEquiv F E G E x) := by
  rw [extendVector, kernel_groupIso, Lie.schemeScalarExtension_tmul, one_smul,
    LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_naturality]

omit [LocallyOfFiniteType G.X.hom] in
private theorem automorphism (τ : L ≃ₐ[K] L) (y : Additive (lieKernel (GKL) L)) :
    Lie.kernelBaseChangeLinearEquiv F K G L (Lie.kernelBaseChangeLinearEquiv K L (GK) L
      (Lie.baseChangeGaloisEquiv K L (GK) τ y)) =
    lieKernelMapLinear G (τ.toAlgHom.restrictScalars F) (Lie.kernelBaseChangeLinearEquiv F K G L
      (Lie.kernelBaseChangeLinearEquiv K L (GK) L y)) := by
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_naturality]

omit [LocallyOfFiniteType G.X.hom] in
private theorem galois_one (σ : E ≃ₐ[F] E) (x : Additive (lieKernel (GE) E)) :
    Lie.kernelBaseChangeLinearEquiv F E G E (Lie.baseChangeGaloisEquiv F E G σ x) =
      lieKernelMapLinear G σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv F E G E x) := by
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]

variable {K L} (σ : E ≃ₐ[F] E) (τ : L ≃ₐ[K] L)
    (h : ∀ x, τ (algebraMap E L x) = algebraMap E L (σ x))
include h

omit [LocallyOfFiniteType G.X.hom] in
private theorem coeff (z : Additive (lieKernel G E)) :
    lieKernelMapLinear G (τ.toAlgHom.restrictScalars F)
        (lieKernelMapLinear G ((Algebra.ofId E L).restrictScalars F) z) =
    lieKernelMapLinear G ((Algebra.ofId E L).restrictScalars F)
      (lieKernelMapLinear G σ.toAlgHom z) := by
  let j := (Algebra.ofId E L).restrictScalars F
  have eq : (τ.toAlgHom.restrictScalars F).comp j = j.comp σ.toAlgHom := AlgHom.ext h
  apply Additive.toMul.injective
  exact (lieKernelMap_comp G j (τ.toAlgHom.restrictScalars F) z.toMul).symm.trans
    ((congrArg (fun f => lieKernelMap G f z.toMul) eq).trans (lieKernelMap_comp G σ.toAlgHom j z.toMul))

theorem galois_extendVector (x : Additive (lieKernel (GE) E)) :
    Lie.baseChangeGaloisEquiv K L (GK) τ (extendVector K L G x) =
      extendVector K L G (Lie.baseChangeGaloisEquiv F E G σ x) := by
  apply (Lie.kernelBaseChangeLinearEquiv K L (GK) L).injective
  apply (Lie.kernelBaseChangeLinearEquiv F K G L).injective
  refine (automorphism K L G τ _).trans ?_
  refine Eq.trans ?_ (kernel_extendVector K L G _).symm
  rw [kernel_extendVector, galois_one]
  exact coeff G σ τ h _

variable {G} [Algebra.IsAlgebraic E L] (P : GaloisPinningData F E G)

omit h in
theorem rootVector (a : P.base.support) :
    (extend K L P).pinning.rootVector (simple K L P a) =
      extendVector K L G (P.pinning.rootVector a) :=
  by
    apply (Lie.kernelBaseChangeLinearEquiv K L (GK) L).injective
    apply (Lie.kernelBaseChangeLinearEquiv F K G L).injective
    rw [kernel_extendVector, vector K L P a, kernel_groupIso, Lie.schemeScalarExtension_tmul,
      one_smul, LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_naturality]

omit h in
private theorem root (a : P.toSplitPinning.base.support) :
    (extend K L P).toSplitPinning.pinning.rootVector (simple K L P a) =
      extendVector K L G (P.toSplitPinning.pinning.rootVector a) := rootVector P a

private theorem root_galois (hp : KostantGalois.PreservesPinning σ P)
    (b : P.toSplitPinning.base.support) :
    Lie.baseChangeGaloisEquiv K L (GK) τ
        ((extend K L P).toSplitPinning.pinning.rootVector (simple K L P b)) =
      (extend K L P).toSplitPinning.pinning.rootVector (simple K L P
        ⟨(P.galoisAction σ).indexEquiv b.val, (hp.based b.val).mp b.property⟩) := by
  refine (congrArg (Lie.baseChangeGaloisEquiv K L (GK) τ) (root (K := K) (L := L) P b)).trans ?_
  refine (galois_extendVector G σ τ h _).trans ?_
  exact (congrArg (extendVector K L G) (hp.simple b)).trans (root P _).symm

/-- Preservation of the pinning passes to compatible automorphisms upstairs. -/
theorem preserves (hp : KostantGalois.PreservesPinning σ P) :
    KostantGalois.PreservesPinning τ (extend K L P) where
  based := based σ τ h P hp.based
  simple a := by
    obtain ⟨b, rfl⟩ := (simple K L P).surjective a
    let c : P.base.support := ⟨(P.galoisAction σ).indexEquiv b.val, (hp.based b.val).mp b.property⟩
    have he : (⟨((extend K L P).galoisAction τ).indexEquiv (simple K L P b).val,
        (based σ τ h P hp.based _).mp (simple K L P b).property⟩ : (extend K L P).base.support) =
          simple K L P c := Subtype.ext (index σ τ h P b.val).symm
    exact (root_galois σ τ h P hp b).trans
      (congrArg (extend K L P).toSplitPinning.pinning.rootVector he.symm)

end Fields

section Local
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum} {S : Set D.I}
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
  {ρ : Γ →* D.datum.Aut}

local notation "E" => SeparableClosure F
local notation "L" => SeparableClosure K

variable [Algebra F (SeparableClosure K)] [Algebra (SeparableClosure F) (SeparableClosure K)] [IsScalarTower F (SeparableClosure F) (SeparableClosure K)] [IsScalarTower F K (SeparableClosure K)]
  [Algebra.IsAlgebraic (SeparableClosure F) (SeparableClosure K)]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {P : GaloisPinningData F (SeparableClosure F) G} {A : LeviCoordinates P.toSplitPinning D S}

/-- If restriction gives the same element of the finite quotient, the extended
pinning and extended coordinates realize the same action on the based datum. -/
theorem compatible (hπ : ∀ τ : Gal(L/K), ∃ σ : Gal(E/F),
    (∀ x, τ (algebraMap E L x) = algebraMap E L (σ x)) ∧ π'.proj τ = π.proj σ)
    (hp : RationalKostant.Compatible π ρ P A) :
    RationalKostant.Compatible π' ρ (extend K L P) (coordinates K L P A) where
  pinned τ := by
    obtain ⟨σ, h, _⟩ := hπ τ
    exact preserves σ τ h P (hp.pinned σ)
  action τ χ := by
    obtain ⟨σ, h, he⟩ := hπ τ
    rw [he]
    exact (action σ τ h P (A.weight χ)).symm.trans
      (congrArg (datum K L P).weightMap (hp.action σ χ))

end Local

end Langlands.Endoscopy.Weighted.ScalarPinning
