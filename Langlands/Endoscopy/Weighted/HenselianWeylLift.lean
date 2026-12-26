import Langlands.Endoscopy.Weighted.HenselianTorusConjugator
import Langlands.GroupScheme.Reductive.LocalRootDatumCharacterBaseChange
import Langlands.GroupScheme.Reductive.AffineSplitNormalizerWeylFinite
import Langlands.GroupScheme.Reductive.AffineSplitNormalizerWeylClauses
import Langlands.GroupScheme.Reductive.AffineSplitNormalizerWeylProof
import Langlands.GroupScheme.Reductive.SplitDataBaseChange
import Langlands.GroupScheme.Reductive.LocalSplitRootSpaces
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.Rational.CrossTorusWeylTransport
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Torus.FibrewiseMaximalTransport
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.HomScheme.TorusChartConstruction

/-! # Lifting Weyl elements of a maximal torus over a strictly Henselian ring -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

section Induces

variable {S S' : Scheme.{u}} (b : S' ⟶ S) {G : GroupScheme S} {I : Type u} [Fintype I]
  {i : splitTorus S I ⟶ G} {J : Type*} {P : RootDatum J (I → ℤ) (I → ℤ)}

/-- A point inducing an element of the Weyl group still induces it after base change, for the
base-changed split torus in its standard coordinates. -/
theorem induces_baseChange {n : Over.mk (𝟙 S) ⟶ G.X} {w : RootPairing.Aut P}
    (h : AffineSplitNormalizerWeyl.Induces i n w) :
    AffineSplitNormalizerWeyl.Induces (P := P)
      ((splitTorus.baseChangeIso b I).inv ≫ (GroupScheme.baseChange b).map i)
      (baseChangeBasePoint b G n) w := by
  obtain ⟨σ, hσ, hc⟩ := h
  have hsq : (GroupScheme.baseChange b).map i ≫ (Iso.refl _).hom =
      CommGroupScheme.groupHom (splitTorus.commBaseChangeIso b I).hom ≫
        ((splitTorus.baseChangeIso b I).inv ≫ (GroupScheme.baseChange b).map i) := by
    rw [Iso.refl_hom, Category.comp_id]
    change _ = (splitTorus.baseChangeIso b I).hom ≫ (splitTorus.baseChangeIso b I).inv ≫
      (GroupScheme.baseChange b).map i
    rw [Iso.hom_inv_id_assoc]
  have h1 := IsNormalizingPoint.transport
    (T := (CommGroupScheme.baseChange b).obj (splitTorus.commGroupScheme S I))
    (T' := splitTorus.commGroupScheme S' I)
    (G := (GroupScheme.baseChange b).obj G) (H := (GroupScheme.baseChange b).obj G)
    (i := (GroupScheme.baseChange b).map i)
    (j := (splitTorus.baseChangeIso b I).inv ≫ (GroupScheme.baseChange b).map i)
    (splitTorus.commBaseChangeIso b I) (Iso.refl _) hsq (hσ.baseChangeBasePoint b)
  refine ⟨(splitTorus.commBaseChangeIso b I).symm ≪≫
      (CommGroupScheme.baseChange b).mapIso σ ≪≫ splitTorus.commBaseChangeIso b I,
    h1.of_point_eq (Category.comp_id _).symm, fun U x m => ?_⟩
  have hx := splitTorus.pointsEquiv_coordinateBaseChangeHom b σ.hom U x
  have hy := splitTorus.pointsEquiv_baseChangeIso_inv b U x
  change ∏ j, splitTorus.pointsEquiv I U (x ≫ (CommGroupScheme.groupHom
    (splitTorus.coordinateBaseChangeHom b σ.hom)).hom.hom) j ^ m j = _
  rw [hx, hc, hy]

end Induces

section Dictionary

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

/-- The affine test scheme of an `R`-algebra `A` is `Spec A` with its structure map. -/
def algSpecOverIso :
    Over.mk (algebraBaseMap R A) ≅ (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) :=
  Over.isoMk (Iso.refl _) (by rw [algSpec_obj_hom]; exact Category.id_comp _)

variable {A}

/-- The `A`-points of a group scheme over `R` are the base points of its base change to
`Spec A`, multiplicatively. -/
def affinePointsBaseChangeEquiv (G : GroupScheme (Spec (CommRingCat.of R))) :
    Lie.AffinePoints G A ≃* (Over.mk (𝟙 (Spec (CommRingCat.of A))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap R A)).obj G).X) :=
  ((G.points.mapIso (algSpecOverIso A).op).groupIsoToMulEquiv).trans
    (baseChangeBasePointsEquiv (algebraBaseMap R A) G).symm

theorem affinePointsBaseChangeEquiv_apply (G : GroupScheme (Spec (CommRingCat.of R)))
    (x : Lie.AffinePoints G A) :
    affinePointsBaseChangeEquiv G x =
      (baseChangeBasePointsEquiv (algebraBaseMap R A) G).symm ((algSpecOverIso A).hom ≫ x) :=
  rfl

theorem affinePointsBaseChangeEquiv_comp {H G : GroupScheme (Spec (CommRingCat.of R))}
    (f : H ⟶ G) (y : Lie.AffinePoints H A) :
    affinePointsBaseChangeEquiv G (y ≫ f.hom.hom) =
      affinePointsBaseChangeEquiv H y ≫
        ((GroupScheme.baseChange (algebraBaseMap R A)).map f).hom.hom := by
  rw [affinePointsBaseChangeEquiv_apply, affinePointsBaseChangeEquiv_apply,
    MulEquiv.symm_apply_eq, baseChangeBasePointsEquiv_comp, MulEquiv.apply_symm_apply,
    Category.assoc]

theorem affinePointsBaseChangeEquiv_constantPoint (G : GroupScheme (Spec (CommRingCat.of R)))
    (n : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ G.X) :
    affinePointsBaseChangeEquiv G (G.constantPoint n _ : Lie.AffinePoints G A) =
      baseChangeBasePoint (algebraBaseMap R A) G n := by
  rw [affinePointsBaseChangeEquiv_apply, baseChangeBasePoint]
  congr 1

theorem exists_affinePointsBaseChangeEquiv_comp_iff
    {H G : GroupScheme (Spec (CommRingCat.of R))} (f : H ⟶ G) (x : Lie.AffinePoints G A) :
    (∃ z : Over.mk (𝟙 (Spec (CommRingCat.of A))) ⟶
        ((GroupScheme.baseChange (algebraBaseMap R A)).obj H).X,
        z ≫ ((GroupScheme.baseChange (algebraBaseMap R A)).map f).hom.hom =
          affinePointsBaseChangeEquiv G x) ↔
      ∃ y : Lie.AffinePoints H A, x = y ≫ f.hom.hom := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(affinePointsBaseChangeEquiv H).symm z, (affinePointsBaseChangeEquiv G).injective ?_⟩
    rw [affinePointsBaseChangeEquiv_comp, MulEquiv.apply_symm_apply, hz]
  · rintro ⟨y, rfl⟩
    exact ⟨affinePointsBaseChangeEquiv H y, (affinePointsBaseChangeEquiv_comp f y).symm⟩

end Dictionary

/-- Precomposing with an isomorphism of group schemes does not change which points factor
through a homomorphism. -/
theorem exists_comp_iso_inv_comp_iff {S : Scheme.{u}} {X Y G : GroupScheme S} {T : Over S}
    (τ : X ≅ Y) (j : X ⟶ G) (x : T ⟶ G.X) :
    (∃ z : T ⟶ Y.X, z ≫ (τ.inv ≫ j).hom.hom = x) ↔ ∃ z : T ⟶ X.X, z ≫ j.hom.hom = x := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z ≫ τ.inv.hom.hom, by rw [Category.assoc, ← Grp.comp_hom_hom]; exact hz⟩
  · rintro ⟨z, hz⟩
    refine ⟨z ≫ τ.hom.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]
    exact hz

/-- **Lifting Weyl elements over a strictly Henselian ring.** Let `i₁ : T₁ ⟶ G` be a closed
fibrewise maximal relative torus of a reductive group over a Henselian local ring `R` with
separably closed residue field, and let `A` be an infinite field over `R`. Every point
`c ∈ G(A)` normalizing the `A`-points of the torus acts on them as the image of some point
`n ∈ G(R)`. -/
theorem exists_affinePoint_conj_eq_of_normalizes {R : Type u} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    {G : GroupScheme (Spec (CommRingCat.of R))} (hG : IsReductive G)
    {T₁ : CommGroupScheme (Spec (CommRingCat.of R))} (i₁ : T₁.toGrp ⟶ G)
    (hT₁ : RelativeTorus.IsTorus T₁.toGrp) (hc₁ : IsClosedSubgroup i₁)
    (hm₁ : IsFibrewiseMaximalTorus i₁)
    (A : Type u) [Field A] [Infinite A] [Algebra R A] (c : Lie.AffinePoints G A)
    (hc : ∀ x : Lie.AffinePoints G A,
      (∃ y : Lie.AffinePoints T₁.toGrp A, x = y ≫ i₁.hom.hom) ↔
        ∃ y : Lie.AffinePoints T₁.toGrp A, c * x * c⁻¹ = y ≫ i₁.hom.hom) :
    ∃ n : Lie.AffinePoints G R, ∀ y : Lie.AffinePoints T₁.toGrp A,
      Lie.affineMap G (Algebra.ofId R A) n * (y ≫ i₁.hom.hom) *
          (Lie.affineMap G (Algebra.ofId R A) n)⁻¹ =
        c * (y ≫ i₁.hom.hom) * c⁻¹ := by
  classical
  let k := IsLocalRing.ResidueField R
  have hk : Function.Surjective (algebraMap R k) := IsLocalRing.residue_surjective
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨I, hI, ⟨e⟩⟩ := hT₁.isSplitTorus_of_henselian hk
  let : Fintype I := Fintype.ofFinite I
  let i : splitTorus (Spec (CommRingCat.of R)) I ⟶ G := e.inv ≫ i₁
  have hic : IsClosedSubgroup i := hc₁.iso_comp e.symm
  have hmax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) i :=
    hm₁.iso_comp (T' := splitTorus.commGroupScheme _ I) e.symm
  obtain ⟨J, P, hP, hlines⟩ := localSplitDataOfFibrewiseMaximalTorus R G hG I i hic hmax
  let b := algebraBaseMap R A
  let G' := (GroupScheme.baseChange b).obj G
  let i' : splitTorus (Spec (CommRingCat.of A)) I ⟶ G' :=
    (splitTorus.baseChangeIso b I).inv ≫ (GroupScheme.baseChange b).map i
  have hG' : IsReductive G' := hG.baseChange b
  have hic' : IsClosedSubgroup i' :=
    (hic.baseChange b).iso_comp (splitTorus.baseChangeIso b I).symm
  have hmax' : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) i' :=
    hmax.baseChange_coordinates b
  have hP' : IsFibrewiseRootDatumOf I G' i' P := hP.baseChange (A := A)
  -- the base points of the torus over `Spec A` are the images of its `A`-points
  let τ := (GroupScheme.baseChange b).mapIso e ≪≫ splitTorus.baseChangeIso b I
  have hi' : i' = τ.inv ≫ (GroupScheme.baseChange b).map i₁ := by
    simp only [i', i, τ, Iso.trans_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  have hrange : ∀ x : Lie.AffinePoints G A,
      affinePointsBaseChangeEquiv G x ∈
          (SubgroupFunctor.range (H := (splitTorus.commGroupScheme _ I).toGrp) i').carrier
            (Over.mk (𝟙 _)) ↔
        ∃ y : Lie.AffinePoints T₁.toGrp A, x = y ≫ i₁.hom.hom := by
    intro x
    rw [SubgroupFunctor.mem_range, hi', exists_comp_iso_inv_comp_iff,
      exists_affinePointsBaseChangeEquiv_comp_iff]
  obtain ⟨hN, hZ⟩ := normalizerPointsInfiniteField A G' (hG.isConnectedReductive_baseChange b)
    (splitTorus.commGroupScheme _ I) i' ⟨isSplitTorus_splitTorus I, hic'⟩
  -- the image of `c` normalizes the base-changed split torus
  have hcN : affinePointsBaseChangeEquiv G c ∈
      normalizerPoints (T := splitTorus.commGroupScheme _ I) i' := by
    rw [hN, Subgroup.mem_normalizer_iff]
    intro h
    obtain ⟨x, rfl⟩ := (affinePointsBaseChangeEquiv G).surjective h
    rw [← map_inv, ← map_mul, ← map_mul, hrange, hrange]
    exact hc x
  obtain ⟨w, hw, hcw⟩ :=
    AffineSplitNormalizerWeyl.exists_weylGroup_of_mem_normalizerPoints hG' i' hic' hmax' hP' hcN
  have : ConnectedSpace (Spec (CommRingCat.of R)) :=
    HomScheme.TorusChart.connectedSpace_spec_of_isLocalRing R
  obtain ⟨n, hn⟩ := (affineSplitNormalizerWeyl R G hG I i J P hic hmax hP hlines).1 w hw
  have hn' : AffineSplitNormalizerWeyl.Induces (P := P) i' (baseChangeBasePoint b G n) w :=
    induces_baseChange b hn
  have h1 := hn'.inv.mul hcw
  rw [mul_inv_cancel] at h1
  have hz := h1.mem_centralizerPoints
  rw [hZ, Subgroup.mem_centralizer_iff] at hz
  refine ⟨G.constantPoint n _, fun y => (affinePointsBaseChangeEquiv G).injective ?_⟩
  have hΦn : affinePointsBaseChangeEquiv G
      (Lie.affineMap G (Algebra.ofId R A) (G.constantPoint n _ : Lie.AffinePoints G R)) =
        baseChangeBasePoint b G n := by
    rw [affineMap_constantPoint, affinePointsBaseChangeEquiv_constantPoint]
  have hy := hz _ ((hrange (y ≫ i₁.hom.hom)).2 ⟨y, rfl⟩)
  simp only [map_mul, map_inv, hΦn]
  set m := baseChangeBasePoint b G n
  set t := affinePointsBaseChangeEquiv G (y ≫ i₁.hom.hom)
  set d := affinePointsBaseChangeEquiv G c
  calc m * t * m⁻¹ = m * (t * (m⁻¹ * d)) * d⁻¹ := by group
    _ = m * (m⁻¹ * d * t) * d⁻¹ := by rw [hy]
    _ = d * t * d⁻¹ := by group

section Forget

variable {C D A : Type u} [CommRing C] [CommRing D] [Algebra C D] [CommRing A] [Algebra C A]
  [Algebra D A] [IsScalarTower C D A] {H H₁ : GroupScheme (Spec (CommRingCat.of C))}
  (i₁ : H₁ ⟶ H)

/-- A point normalizing the `A`-points of a subgroup still normalizes them after base change
along `C → D`. -/
theorem forgetBaseChangeMulEquiv_symm_normalizes (c : Lie.AffinePoints H A)
    (hc : ∀ x : Lie.AffinePoints H A,
      (∃ y : Lie.AffinePoints H₁ A, x = y ≫ i₁.hom.hom) ↔
        ∃ y : Lie.AffinePoints H₁ A, c * x * c⁻¹ = y ≫ i₁.hom.hom)
    (x : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) A) :
    (∃ y : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H₁) A,
        x = y ≫ ((GroupScheme.baseChange (Spec.algebraMap C D)).map i₁).hom.hom) ↔
      ∃ y : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H₁) A,
        (forgetBaseChangeMulEquiv H).symm c * x * ((forgetBaseChangeMulEquiv H).symm c)⁻¹ =
          y ≫ ((GroupScheme.baseChange (Spec.algebraMap C D)).map i₁).hom.hom := by
  rw [← exists_forgetBaseChangeMulEquiv_eq_comp_iff, ← exists_forgetBaseChangeMulEquiv_eq_comp_iff,
    map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  exact hc _

/-- A point over `D` acting on the `A`-points of a base-changed subgroup like `c` gives, after
forgetting the base change, a point acting on the `A`-points of the subgroup like the image
of `c`. -/
theorem forgetBaseChangeMulEquiv_conj_eq
    (c : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) A)
    (n : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H) D)
    (hn : ∀ y : Lie.AffinePoints ((GroupScheme.baseChange (Spec.algebraMap C D)).obj H₁) A,
      Lie.affineMap _ (Algebra.ofId D A) n *
          (y ≫ ((GroupScheme.baseChange (Spec.algebraMap C D)).map i₁).hom.hom) *
          (Lie.affineMap _ (Algebra.ofId D A) n)⁻¹ =
        c * (y ≫ ((GroupScheme.baseChange (Spec.algebraMap C D)).map i₁).hom.hom) * c⁻¹)
    (y : Lie.AffinePoints H₁ A) :
    Lie.affineMap H (IsScalarTower.toAlgHom C D A) (forgetBaseChangeMulEquiv H n) *
        (y ≫ i₁.hom.hom) *
        (Lie.affineMap H (IsScalarTower.toAlgHom C D A) (forgetBaseChangeMulEquiv H n))⁻¹ =
      forgetBaseChangeMulEquiv H c * (y ≫ i₁.hom.hom) * (forgetBaseChangeMulEquiv H c)⁻¹ := by
  obtain ⟨y', rfl⟩ := (forgetBaseChangeMulEquiv (C := C) (D := D) (A := A) H₁).surjective y
  rw [← forgetBaseChangeMulEquiv_comp, ← forgetBaseChangeMulEquiv_affineMap]
  simpa only [map_mul, map_inv] using congrArg (forgetBaseChangeMulEquiv H) (hn y')

end Forget

end Langlands.Endoscopy.Weighted
