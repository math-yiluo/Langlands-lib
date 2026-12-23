import Langlands.Endoscopy.Weighted.FacetHyperspecialLattice
import Langlands.Endoscopy.Weighted.FacetHyperspecialSplit
import Langlands.BruhatTits.IntegralModels.SplitTorusDepthZero
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.GroupScheme.Torus.ZeroDifferential
import Langlands.GroupScheme.IntegralModel.SplitTorusBoundedPoints

/-! # Integral toral vectors of a test chart lie in the geometric lattice -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe i x y r u g

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.GroupScheme

namespace splitTorus

section Coordinates

variable {R : CommRingCat.{u}} (I : Type u) [Finite I]

local instance splitAffineSpec : IsAffineHom (splitTorus (Spec R) I).X.hom :=
  isAffineHom_splitTorus_spec R I

/-- Infinitesimal coordinates of a split torus are natural in the coefficient algebra. -/
theorem lieKernelMapLinear_infinitesimalLinear {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (v : I → A) :
    lieKernelMapLinear (splitTorus (Spec R) I) f (infinitesimalLinear I A v) =
      infinitesimalLinear I B (fun j => f (v j)) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply (algebraPointsEquiv I (DualNumber B)).injective
  change algebraPointsEquiv I (DualNumber B) (Lie.affineMap _
      (GeneralLinear.DualNumber.coefficientAlgMap f)
      ((algebraPointsEquiv I (DualNumber A)).symm fun j => infinitesimalUnit A (v j))) =
    algebraPointsEquiv I (DualNumber B)
      ((algebraPointsEquiv I (DualNumber B)).symm fun j => infinitesimalUnit B (f (v j)))
  rw [algebraPointsEquiv_naturality, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  funext j
  apply Units.ext
  apply TrivSqZeroExt.ext
  · exact map_one f
  · rfl

end Coordinates

section BaseChange

variable (k K : Type u) [CommRing k] [CommRing K] [Algebra k K] (I : Type u) [Finite I]

local instance splitAffineBase : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) I).X.hom :=
  isAffineHom_splitTorus_spec _ I

/-- The unit coordinates of a point of the split torus over `K` are unchanged when the point is
carried to the base change of the split torus over `k` and then to a point of the split torus
over `k`. -/
theorem algebraPointsEquiv_affineBaseChangeEquiv (B : Type u) [CommRing B] [Algebra k B]
    [Algebra K B] [IsScalarTower k K B]
    (z : Lie.AffinePoints (splitTorus (Spec (CommRingCat.of K)) I) B) :
    algebraPointsEquiv (R := CommRingCat.of k) I B
        (Lie.affineBaseChangeEquiv k K (splitTorus (Spec (CommRingCat.of k)) I) B
          (z ≫ (baseChangeIso (algebraBaseMap k K) I).inv.hom.hom)) =
      algebraPointsEquiv I B z := by
  refine Eq.trans ?_ (affinePointsEquiv_baseChangeIso_inv I (algebraBaseMap k K)
    ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K B))).hom z)
  exact IntegralModel.SplitTorusClosure.affinePointsEquiv_eq_of_left_eq _ _
    ((Lie.affineBaseChangeEquiv_left k K _ B _).trans rfl)

end BaseChange

end splitTorus

namespace IntegralModel

section SplitTorusModel

variable (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (I : Type u) [Fintype I]

local instance splitAffineInt : IsAffineHom (splitTorus (Spec (CommRingCat.of R)) I).X.hom :=
  isAffineHom_splitTorus_spec _ I

local instance splitAffineGen : IsAffineHom (splitTorus (Spec (CommRingCat.of K)) I).X.hom :=
  isAffineHom_splitTorus_spec _ I

/-- The Lie map of the split torus model sends the tangent vector with coordinates `v` in `R`
to the tangent vector of the generic split torus with the same coordinates in `K`. -/
theorem splitTorusModel_lieMap_infinitesimalLinear (v : I → R) :
    (splitTorusModel R K I).lieMap (splitTorus.infinitesimalLinear (R := CommRingCat.of R) I R v) =
      (GenericLie.equiv R _).symm (splitTorus.infinitesimalLinear (R := CommRingCat.of K) I K
        (fun j => algebraMap R K (v j))) := by
  change (GenericLie.equiv R _).symm
      (lieKernelLinearEquiv (splitTorus.baseChangeIso (Spec.algebraMap R K) I) K
        ((Lie.kernelBaseChangeLinearEquiv R K (splitTorus (Spec (CommRingCat.of R)) I) K).symm
          (lieKernelMapLinear (splitTorus (Spec (CommRingCat.of R)) I) (Algebra.ofId R K)
            (splitTorus.infinitesimalLinear (R := CommRingCat.of R) I R v)))) = _
  rw [splitTorus.lieKernelMapLinear_infinitesimalLinear]
  set w : I → K := fun j => algebraMap R K (v j) with hw
  change (GenericLie.equiv R _).symm
      (lieKernelLinearEquiv (splitTorus.baseChangeIso (Spec.algebraMap R K) I) K
        ((Lie.kernelBaseChangeLinearEquiv R K (splitTorus (Spec (CommRingCat.of R)) I) K).symm
          (splitTorus.infinitesimalLinear (R := CommRingCat.of R) I K w))) = _
  congr 1
  set y := (Lie.kernelBaseChangeLinearEquiv R K (splitTorus (Spec (CommRingCat.of R)) I) K).symm
    (splitTorus.infinitesimalLinear (R := CommRingCat.of R) I K w) with hy
  have hy' : Lie.kernelBaseChangeLinearEquiv R K (splitTorus (Spec (CommRingCat.of R)) I) K y =
      splitTorus.infinitesimalLinear (R := CommRingCat.of R) I K w :=
    LinearEquiv.apply_symm_apply _ _
  have hval : Lie.affineBaseChangeEquiv R K (splitTorus (Spec (CommRingCat.of R)) I)
      (DualNumber K) y.toMul.val =
        (splitTorus.algebraPointsEquiv (R := CommRingCat.of R) I (DualNumber K)).symm
          fun j => splitTorus.infinitesimalUnit K (w j) :=
    congrArg (fun t => t.toMul.val) hy'
  have key := splitTorus.algebraPointsEquiv_affineBaseChangeEquiv R K I (DualNumber K)
    (y.toMul.val ≫ (splitTorus.baseChangeIso (algebraBaseMap R K) I).hom.hom.hom)
  rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id,
    hval, MulEquiv.apply_symm_apply] at key
  apply Additive.toMul.injective
  apply Subtype.ext
  apply (splitTorus.algebraPointsEquiv (R := CommRingCat.of K) I (DualNumber K)).injective
  change splitTorus.algebraPointsEquiv I (DualNumber K)
      (y.toMul.val ≫ (splitTorus.baseChangeIso (algebraBaseMap R K) I).hom.hom.hom) =
    splitTorus.algebraPointsEquiv I (DualNumber K)
      ((splitTorus.algebraPointsEquiv I (DualNumber K)).symm
        fun j => splitTorus.infinitesimalUnit K (w j))
  rw [MulEquiv.apply_symm_apply]
  exact key.symm

variable {R K I}

/-- A split torus of an integral model, as a morphism of models from the split torus model. -/
def splitTorusModelHom {G : GroupScheme (Spec (CommRingCat.of K))} (N : IntegralModel R K G)
    (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ N.group) :
    (splitTorusModel R K I).Hom N (N.genericSplitTorusHom j) where
  hom := j
  generic_comm := by
    change _ = (splitTorus.baseChangeIso (Spec.algebraMap R K) I).hom ≫
      ((splitTorus.baseChangeIso (Spec.algebraMap R K) I).inv ≫
        ((GroupScheme.baseChange (Spec.algebraMap R K)).map j ≫ N.genericIso.hom))
    rw [Iso.hom_inv_id_assoc]

end SplitTorusModel

end IntegralModel

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted.Facet

open GroupScheme Ngo Nonstandard
open scoped GeometricLie ValuativeRel

set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- **Integral toral vectors lie in the geometric lattice.** Let `O` be a domain with fraction
field `K` whose image in `K` consists of the elements of nonnegative valuation, and let `i` be a
split torus of the base change of `C.B` to `O` whose generic fibre is the split maximal torus of
the pinning `a.p`. If all coordinates of a toral point `X` have nonnegative valuation, then its
expansion `e.chart.expand (X, 0)` lies in the geometric lattice. -/
theorem TestPinning.toral_mem_of_nonneg {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (O : Type u) [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K]
    [Algebra ↥𝒪[F] O] [Algebra ↥𝒪[F] K] [IsScalarTower ↥𝒪[F] O K] [IsScalarTower ↥𝒪[F] F K]
    (hO : ∀ z : K, 0 ≤ ν z ↔ ∃ o : O, algebraMap O K o = z) {I : Type u} [Fintype I]
    (i : splitTorus (Spec (CommRingCat.of O)) I ⟶ (C.B.baseChange O K).group)
    (φ : splitTorus (Spec (CommRingCat.of K)) I ≅ a.p.toSplitPinning.torus.toGrp)
    (hi : (C.B.baseChange O K).genericSplitTorusHom i = φ.hom ≫ a.p.toSplitPinning.inclusion)
    (X : ToralPoint D K) (hX : ∀ χ, 0 ≤ ν (X χ)) :
    e.chart.expand (X, 0) ∈ C.geometricLattice := by
  classical
  have : IsAffineHom (splitTorus (Spec (CommRingCat.of K)) I).X.hom :=
    isAffineHom_splitTorus_spec _ I
  have : IsAffineHom (splitTorus (Spec (CommRingCat.of O)) I).X.hom :=
    isAffineHom_splitTorus_spec _ I
  let kbc := Lie.kernelBaseChangeLinearEquiv F K C.G K
  obtain ⟨ξ, hξ, hE⟩ := e.chart.toral X
  have hE' : e.chart.expand (X, 0) = kbc (toralVector a.p.toSplitPinning ξ) := by
    rw [hE]
    change adjoint C.G K 1 _ = _
    rw [map_one]
    rfl
  -- the coordinates of `ξ` in the split torus
  let ζ : Additive (lieKernel (splitTorus (Spec (CommRingCat.of K)) I) K) :=
    Additive.ofMul (Lie.targetMap φ.inv K ξ)
  let v : I → K := (splitTorus.infinitesimalLinearEquiv (R := CommRingCat.of K) I K).symm ζ
  have hv : splitTorus.infinitesimalLinear (R := CommRingCat.of K) I K v = ζ :=
    (splitTorus.infinitesimalLinearEquiv (R := CommRingCat.of K) I K).apply_symm_apply ζ
  have hvint (j : I) : 0 ≤ ν (v j) := by
    let χ := (splitTorus.characterLatticeEquiv K I).symm (Pi.single j 1)
    let ψ := characterLattice.comapIso φ.symm χ
    have h1 := splitTorus.characterValue_infinitesimalPoint K I χ v
    rw [AddEquiv.apply_symm_apply] at h1
    have hsum : ∑ l, (((Pi.single j (1 : ℤ) : I → ℤ) l : ℤ) : K) * v l = v j := by
      simp [Pi.single_apply]
    have h3 : (splitTorus.infinitesimalPoint (R := CommRingCat.of K) I K v).val =
        ξ.val ≫ φ.inv.hom.hom :=
      congrArg (fun t => t.toMul.val) hv
    have h2 : v j = (Lie.characterValue χ (ξ.val ≫ φ.inv.hom.hom) : DualNumber K).snd := by
      rw [← h3, h1, hsum]
      rfl
    have h4 : Lie.characterValue ψ ξ.val = Lie.characterValue χ (ξ.val ≫ φ.inv.hom.hom) :=
      Lie.characterValue_comp _ _ _
    have h5 := hξ ψ
    obtain ⟨χ', hχ'⟩ := e.chart.L.weight.surjective ψ
    have hvj : v j = X χ' := by
      rw [h2, ← h4, ← h5, ← hχ', LeviCoordinates.coordinates_apply]
    rw [hvj]
    exact hX χ'
  -- an integral tangent vector of the split torus over `O`
  choose vO hvO using fun j => (hO (v j)).1 (hvint j)
  let tO := splitTorus.infinitesimalLinear (R := CommRingCat.of O) I O vO
  have hlie := (IntegralModel.splitTorusModelHom (C.B.baseChange O K) i).lieMap_naturality tO
  rw [IntegralModel.splitTorusModel_lieMap_infinitesimalLinear] at hlie
  have hw : (fun j => algebraMap O K (vO j)) = v := funext hvO
  rw [hw, hv, GenericLie.map_apply, LinearEquiv.apply_symm_apply] at hlie
  have hcomp : Lie.targetMapLinear ((C.B.baseChange O K).genericSplitTorusHom i) K ζ =
      toralVector a.p.toSplitPinning ξ := by
    rw [hi]
    apply Additive.toMul.injective
    apply Subtype.ext
    change (ξ.val ≫ φ.inv.hom.hom) ≫ (φ.hom ≫ a.p.toSplitPinning.inclusion).hom.hom =
      ξ.val ≫ a.p.toSplitPinning.inclusion.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc, ← Category.assoc φ.inv.hom.hom, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.id_comp]
  rw [hcomp] at hlie
  rw [hE']
  refine (LocalModel.mem_geometricLattice_iff_baseChange C.B O C.smooth hO _).2 ?_
  change (GenericLie.equiv O _).symm (kbc.symm (kbc (toralVector a.p.toSplitPinning ξ))) ∈ _
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨_, hlie⟩

/-- **Toral coordinates of the geometric lattice.** Under the hypotheses of
`TestPinning.toral_mem_of_nonneg`, the expansion `e.chart.expand (X, 0)` of a toral point lies
in the geometric lattice if and only if all coordinates of `X` have nonnegative valuation. -/
theorem TestPinning.toral_mem_iff {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (O : Type u) [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K]
    [Algebra ↥𝒪[F] O] [Algebra ↥𝒪[F] K] [IsScalarTower ↥𝒪[F] O K] [IsScalarTower ↥𝒪[F] F K]
    (hO : ∀ z : K, 0 ≤ ν z ↔ ∃ o : O, algebraMap O K o = z) {I : Type u} [Fintype I]
    (i : splitTorus (Spec (CommRingCat.of O)) I ⟶ (C.B.baseChange O K).group)
    (φ : splitTorus (Spec (CommRingCat.of K)) I ≅ a.p.toSplitPinning.torus.toGrp)
    (hi : (C.B.baseChange O K).genericSplitTorusHom i = φ.hom ≫ a.p.toSplitPinning.inclusion)
    (X : ToralPoint D K) :
    e.chart.expand (X, 0) ∈ C.geometricLattice ↔ ∀ χ, 0 ≤ ν (X χ) :=
  ⟨fun h => a.toral_nonneg_of_mem e X h, a.toral_mem_of_nonneg e O hO i φ hi X⟩

section Integral

open LocalGalois LocalGalois.Separable

set_option synthInstance.maxHeartbeats 400000

attribute [local instance] splitNormedField splitUltrametric splitComplete splitHasExtension
  splitIntegerAlgebra splitScalarTower splitHenselian splitResidue

set_option maxHeartbeats 4000000 in
/-- **Integral toral vectors of an integral Levi datum.** If `C` is integral, then for every toral
point `X` all of whose coordinates have nonnegative valuation, the expansion `e.chart.expand (X, 0)`
lies in the geometric lattice. The integral split torus is the one of
`exists_integralSplitTorus`, over the valuation ring of the separable closure. -/
theorem TestPinning.toral_mem_of_integral (C : LocalLevi π ρ S) (hC : C.Integral)
    (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w) :
    ∀ X : ToralPoint D K, (∀ χ, 0 ≤ ν (X χ)) → e.chart.expand (X, 0) ∈ C.geometricLattice := by
  obtain ⟨I, _, j, φ, -, -, hj⟩ := exists_integralSplitTorus C hC a
  exact a.toral_mem_of_nonneg e (extensionIntegers F (SeparableClosure F)) integers_iff j φ hj

end Integral

end Langlands.Endoscopy.Weighted.Facet
