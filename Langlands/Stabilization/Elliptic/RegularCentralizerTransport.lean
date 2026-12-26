import Langlands.Stabilization.Elliptic.RegularOrbitalData
import Langlands.Stabilization.Elliptic.GeometricAdeleGalois
import Langlands.Stabilization.Elliptic.CocenterApproximationReduction
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.Global.AdelicGroupPolish
import Langlands.BaseChange.RegularTransferMeasures
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # The adelic torus as the centralizer of a regular elliptic adelic point -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open GroupScheme Global TraceFormula BaseChange
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
  {J G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

namespace InnerIdentification

variable (e : InnerIdentification J G) (z : StrongClass F J)

/-- The regular datum of a stable class: the reference group, the chosen torus and
representative, the inner twisting, and the group itself as group of discrepancies. -/
def datum : RegularDatum F G where
  G₀ := J
  a := z.rep.a
  γ₀ := z.rep.element
  ψ := e.ψ
  D := G
  d := 𝟙 G

theorem datum_geometricPoint : (e.datum z).geometricPoint = e.point z := rfl

theorem torusMap_eq (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    e.torusMap z t = (e.datum z).torusImage
      (TensorGaloisPoint.extend F K (Adeles F) z.rep.a.torus.toGrp t) := rfl

theorem datum_derivedImage (y : OverAdeles F G) : (e.datum z).derivedImage y = y := by
  change y ≫ (𝟙 G : G ⟶ G).hom.hom = y
  exact Category.comp_id y

theorem datum_isDiscrepancy (σ : Γ) :
    ∃ u : Lie.AffinePoints G K, (e.datum z).IsDiscrepancy σ u := by
  obtain ⟨u, hu⟩ := e.inner σ
  refine ⟨u, fun x => ?_⟩
  have h : (e.datum z).D.affinePointsTarget (e.datum z).d (CommAlgCat.of F K) u = u :=
    Category.comp_id u
  rw [h]
  exact hu x

/-- A point of the adelic locus is conjugate over the geometric adeles to the diagonal image
of the geometric representative. -/
theorem exists_conjugator (x : adelicLocus F G (e.image z)) :
    ∃ g : OverAdeles F G, g * TensorGaloisPoint.extend F K (Adeles F) G x.val * g⁻¹ =
      geometricDiagonal F G (e.point z) := by
  have hγ' : ConjClasses.mk (G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] Adeles F ⊗[F] K)) x.val) =
      ConjClasses.mk (G.affinePointMap (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeRight : K →ₐ[F] Adeles F ⊗[F] K)) (e.point z)) :=
    x.property
  obtain ⟨c, hc'⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hγ')
  let φ : Adeles F ⊗[F] K →ₐ[F] B := (Algebra.TensorProduct.comm F (Adeles F) K).toAlgHom
  refine ⟨Lie.affineMap G φ c, ?_⟩
  have key := congrArg (Lie.affineMap G φ) hc'
  rw [map_mul, map_mul, map_inv] at key
  have e1 : Lie.affineMap G φ (G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] Adeles F ⊗[F] K)) x.val) =
      TensorGaloisPoint.extend F K (Adeles F) G x.val :=
    (Lie.affineMap_comp G _ _ x.val).symm
  have e2 : Lie.affineMap G φ (G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeRight : K →ₐ[F] Adeles F ⊗[F] K)) (e.point z)) =
      geometricDiagonal F G (e.point z) :=
    (Lie.affineMap_comp G _ _ _).symm
  rw [e1, e2] at key
  exact key

variable {e z}

section Galois

variable {x : AdelicGroupPoints F G} {g : OverAdeles F G}

/-- Galois conjugation moves a conjugator by a discrepancy on the left and by the torus image. -/
theorem exists_conjugate_conjugator
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (σ : Γ) :
    ∃ (u : Lie.AffinePoints G K) (w : OverAdeles F z.rep.a.torus.toGrp),
      (e.datum z).IsDiscrepancy σ u ∧
      TensorGaloisPoint.conjugate F K (Adeles F) G σ g =
        geometricDiagonal F G u * (e.datum z).torusImage w * g := by
  obtain ⟨u, hu⟩ := e.datum_isDiscrepancy z σ
  have hpt : Lie.affineMap G σ.toAlgHom (e.point z) = u * e.point z * u⁻¹ := by
    have h := hu (extendSection F J K z.rep.element)
    have h1 : (e.datum z).D.affinePointsTarget (e.datum z).d (CommAlgCat.of F K) u = u :=
      Category.comp_id u
    rw [h1] at h
    have h2 : Lie.affineMap J σ.toAlgHom (extendSection F J K z.rep.element) =
        extendSection F J K z.rep.element := RegularDatum.affineMap_extendSection J _ _
    change Lie.affineMap G σ.toAlgHom (e.point z) = u * e.ψ.toFun (𝟙 _)
      (Lie.affineMap J σ.toAlgHom (extendSection F J K z.rep.element)) * u⁻¹ at h
    rw [h2] at h
    exact h
  have hD : TensorGaloisPoint.conjugate F K (Adeles F) G σ (geometricDiagonal F G (e.point z)) =
      geometricDiagonal F G u * geometricDiagonal F G (e.point z) *
        (geometricDiagonal F G u)⁻¹ := by
    rw [RegularDatum.conjugate_geometricDiagonal, hpt, map_mul, map_mul, map_inv]
  have hσ := congrArg (TensorGaloisPoint.conjugate F K (Adeles F) G σ) hg
  rw [map_mul, map_mul, map_inv, TensorGaloisPoint.conjugate_extend, hD] at hσ
  set X := TensorGaloisPoint.extend F K (Adeles F) G x
  set D := geometricDiagonal F G (e.point z)
  set U := geometricDiagonal F G u
  set g' := TensorGaloisPoint.conjugate F K (Adeles F) G σ g
  have hc : (U⁻¹ * g' * g⁻¹) * D = D * (U⁻¹ * g' * g⁻¹) := by
    calc (U⁻¹ * g' * g⁻¹) * D = U⁻¹ * (g' * X * g'⁻¹) * g' * g⁻¹ := by rw [← hg]; group
      _ = U⁻¹ * (U * D * U⁻¹) * g' * g⁻¹ := by rw [hσ]
      _ = D * (U⁻¹ * g' * g⁻¹) := by group
  obtain ⟨w, hw⟩ := ((e.datum z).commute_geometricPoint_iff z.rep.centralizer _).1 hc
  refine ⟨u, w, hu, ?_⟩
  rw [RegularDatum.torusImage_apply, hw]
  change g' = U * (U⁻¹ * g' * g⁻¹) * g
  group

/-- Conjugating the torus image by a conjugator is compatible with Galois conjugation. -/
theorem conjugate_conj_torusImage (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (σ : Γ) (s : OverAdeles F z.rep.a.torus.toGrp) :
    TensorGaloisPoint.conjugate F K (Adeles F) G σ (g⁻¹ * (e.datum z).torusImage s * g) =
      g⁻¹ * (e.datum z).torusImage
        (TensorGaloisPoint.conjugate F K (Adeles F) z.rep.a.torus.toGrp σ s) * g := by
  obtain ⟨u, w, hu, hσg⟩ := exists_conjugate_conjugator hg σ
  rw [map_mul, map_mul, map_inv, hσg, (e.datum z).conjugate_torusImage hG hu s,
    datum_derivedImage]
  set U := geometricDiagonal F G u
  set a := (e.datum z).torusImage w
  set b := (e.datum z).torusImage
    (TensorGaloisPoint.conjugate F K (Adeles F) z.rep.a.torus.toGrp σ s)
  have hab : a * b = b * a := (e.datum z).torusImage_commute _ _
  calc (U * a * g)⁻¹ * (U * b * U⁻¹) * (U * a * g) = g⁻¹ * a⁻¹ * (b * a) * g := by group
    _ = g⁻¹ * a⁻¹ * (a * b) * g := by rw [hab]
    _ = g⁻¹ * b * g := by group

end Galois

section Transport

variable {x : AdelicGroupPoints F G} {g : OverAdeles F G}

theorem exists_transport [IsAffine G.X.left] (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    ∃ y : AdelicGroupPoints F G,
      TensorGaloisPoint.extend F K (Adeles F) G y = g⁻¹ * e.torusMap z t * g :=
  TensorGaloisPoint.exists_extend_eq_of_isGalois F K (Adeles F) G _ fun σ => by
    rw [torusMap_eq, conjugate_conj_torusImage hG hg, TensorGaloisPoint.conjugate_extend]

/-- The adelic point whose geometric extension is the torus image conjugated by `g⁻¹`. -/
def transportPoint [IsAffine G.X.left] (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    AdelicGroupPoints F G :=
  (exists_transport hG hg t).choose

theorem extend_transportPoint [IsAffine G.X.left] (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    TensorGaloisPoint.extend F K (Adeles F) G (transportPoint hG hg t) =
      g⁻¹ * e.torusMap z t * g :=
  (exists_transport hG hg t).choose_spec

/-- The transport as a homomorphism of adelic groups. -/
def transportHom [IsAffine G.X.left] (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) :
    AdelicGroupPoints F z.rep.a.torus.toGrp →* AdelicGroupPoints F G where
  toFun := transportPoint hG hg
  map_one' := TensorGaloisPoint.extend_injective F K (Adeles F) G (by
    rw [extend_transportPoint, map_one, map_one]
    group)
  map_mul' s t := TensorGaloisPoint.extend_injective F K (Adeles F) G (by
    rw [map_mul, extend_transportPoint, extend_transportPoint, extend_transportPoint, map_mul]
    group)

theorem extend_transportHom [IsAffine G.X.left] (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    TensorGaloisPoint.extend F K (Adeles F) G (transportHom hG hg t) =
      g⁻¹ * e.torusMap z t * g :=
  extend_transportPoint hG hg t

theorem torusMap_commute (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    e.torusMap z t * geometricDiagonal F G (e.point z) =
      geometricDiagonal F G (e.point z) * e.torusMap z t :=
  ((e.datum z).commute_geometricPoint_iff z.rep.centralizer _).2
    ⟨TensorGaloisPoint.extend F K (Adeles F) _ t, rfl⟩

theorem transportHom_mem [IsAffine G.X.left] (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    transportHom hG hg t ∈ twistedCentralizer (MonoidHom.id _) x := by
  rw [mem_twistedCentralizer, MonoidHom.id_apply]
  apply TensorGaloisPoint.extend_injective F K (Adeles F) G
  rw [map_mul, map_mul, map_inv, extend_transportHom]
  have hX : TensorGaloisPoint.extend F K (Adeles F) G x =
      g⁻¹ * geometricDiagonal F G (e.point z) * g := by rw [← hg]; group
  have hτ := torusMap_commute (e := e) t
  rw [hX]
  set τ := e.torusMap z t
  set D := geometricDiagonal F G (e.point z)
  calc (g⁻¹ * τ * g)⁻¹ * (g⁻¹ * D * g) * (g⁻¹ * τ * g) = g⁻¹ * τ⁻¹ * (D * τ) * g := by group
    _ = g⁻¹ * τ⁻¹ * (τ * D) * g := by rw [hτ]
    _ = g⁻¹ * D * g := by group

theorem transportHom_injective [IsAffine G.X.left] [IsAffine z.rep.a.torus.toGrp.X.left]
    (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) :
    Function.Injective (transportHom hG hg) := by
  intro s t h
  have h' := congrArg (TensorGaloisPoint.extend F K (Adeles F) G) h
  rw [extend_transportHom, extend_transportHom, mul_left_inj, mul_right_inj, torusMap_eq,
    torusMap_eq] at h'
  exact TensorGaloisPoint.extend_injective F K (Adeles F) z.rep.a.torus.toGrp
    ((e.datum z).torusImage_injective h')

theorem transportHom_surjective [IsAffine G.X.left] [IsAffine z.rep.a.torus.toGrp.X.left]
    (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (y : twistedCentralizer (MonoidHom.id _) x) :
    ∃ t, transportHom hG hg t = y.val := by
  have hy : y.val⁻¹ * x * y.val = x := y.property
  set Y := TensorGaloisPoint.extend F K (Adeles F) G y.val
  set X := TensorGaloisPoint.extend F K (Adeles F) G x
  set D := geometricDiagonal F G (e.point z)
  have hY : Y⁻¹ * X * Y = X := by
    have := congrArg (TensorGaloisPoint.extend F K (Adeles F) G) hy
    rwa [map_mul, map_mul, map_inv] at this
  have hXY : Y * X = X * Y := by
    calc Y * X = Y * (Y⁻¹ * X * Y) := by rw [hY]
      _ = X * Y := by group
  have hc : (g * Y * g⁻¹) * D = D * (g * Y * g⁻¹) := by
    rw [← hg]
    calc g * Y * g⁻¹ * (g * X * g⁻¹) = g * (Y * X) * g⁻¹ := by group
      _ = g * (X * Y) * g⁻¹ := by rw [hXY]
      _ = g * X * g⁻¹ * (g * Y * g⁻¹) := by group
  obtain ⟨w, hw⟩ := ((e.datum z).commute_geometricPoint_iff z.rep.centralizer _).1 hc
  have hw' : (e.datum z).torusImage w = g * Y * g⁻¹ := hw
  have hfix : ∀ σ : Γ, TensorGaloisPoint.conjugate F K (Adeles F) _ σ w = w := by
    intro σ
    apply (e.datum z).torusImage_injective
    have h1 := conjugate_conj_torusImage hG hg σ w
    have hYfix : TensorGaloisPoint.conjugate F K (Adeles F) G σ Y = Y :=
      TensorGaloisPoint.conjugate_extend F K (Adeles F) G σ y.val
    have h3 : g⁻¹ * (e.datum z).torusImage w * g = Y := by rw [hw']; group
    rw [h3, hYfix] at h1
    show (e.datum z).torusImage
      (TensorGaloisPoint.conjugate F K (Adeles F) z.rep.a.torus.toGrp σ w) =
        (e.datum z).torusImage w
    rw [hw', h1]
    group
  obtain ⟨t, ht⟩ :=
    TensorGaloisPoint.exists_extend_eq_of_isGalois F K (Adeles F) z.rep.a.torus.toGrp w hfix
  refine ⟨t, TensorGaloisPoint.extend_injective F K (Adeles F) G ?_⟩
  rw [extend_transportHom, torusMap_eq, ht, hw']
  group
  rfl

end Transport

section Continuity

variable {x : AdelicGroupPoints F G} {g : OverAdeles F G}

omit [NumberField F] in
/-- Coordinates of a point after extension of coefficients. -/
theorem coordinates_affineMap {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
    {A A' : Type} [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A'] (f : A →ₐ[F] A')
    (y : Lie.AffinePoints H A) :
    GaloisPoint.coordinates F H A' (Lie.affineMap H f y) =
      f.comp (GaloisPoint.coordinates F H A y) := by
  ext a
  rw [GaloisPoint.coordinates_apply, AlgHom.comp_apply, GaloisPoint.coordinates_apply]
  exact H.affinePointEvaluation_map (CommAlgCat.ofHom f) y a

variable (z) in
/-- The ring `B ⊗ Γ(T)`, over which the torus has its universal point over `B`. -/
abbrev UniversalRing [IsAffine z.rep.a.torus.toGrp.X.left] :=
  B ⊗[F] AffineCoordinateRing F z.rep.a.torus.toGrp.X

variable (z) in
/-- The universal point of the torus over `B ⊗ Γ(T)`. -/
def universalPoint [IsAffine z.rep.a.torus.toGrp.X.left] :
    Lie.AffinePoints z.rep.a.torus.toGrp (UniversalRing z) :=
  (GaloisPoint.coordinates F z.rep.a.torus.toGrp (UniversalRing z)).symm
    Algebra.TensorProduct.includeRight

/-- Specialization of the universal point at an adelic point of the torus. -/
def specialize [IsAffine z.rep.a.torus.toGrp.X.left]
    (t : AdelicGroupPoints F z.rep.a.torus.toGrp) : UniversalRing z →ₐ[F] B :=
  Algebra.TensorProduct.lift (AlgHom.id F B)
    ((Algebra.TensorProduct.includeRight : Adeles F →ₐ[F] B).comp
      (GaloisPoint.coordinates F z.rep.a.torus.toGrp (Adeles F) t))
    (fun _ _ => Commute.all _ _)

theorem specialize_comp_includeLeft [IsAffine z.rep.a.torus.toGrp.X.left]
    (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    (specialize t).comp (Algebra.TensorProduct.includeLeft : B →ₐ[F] UniversalRing z) =
      AlgHom.id F B :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

theorem affineMap_universalPoint [IsAffine z.rep.a.torus.toGrp.X.left]
    (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    Lie.affineMap _ (specialize t) (universalPoint z) =
      TensorGaloisPoint.extend F K (Adeles F) z.rep.a.torus.toGrp t := by
  apply (GaloisPoint.coordinates F z.rep.a.torus.toGrp B).injective
  rw [coordinates_affineMap, TensorGaloisPoint.extend, coordinates_affineMap, universalPoint,
    Equiv.apply_symm_apply]
  exact Algebra.TensorProduct.lift_comp_includeRight' _ _ _

variable (z) in
/-- The structure map `Spec(B ⊗ Γ(T)) → Spec F̄`. -/
abbrev universalStructure [IsAffine z.rep.a.torus.toGrp.X.left] :
    (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (UniversalRing z))) ⟶
      (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K)) :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeLeft : B →ₐ[F] UniversalRing z).comp
      (Algebra.TensorProduct.includeLeft : K →ₐ[F] B))).op

/-- The conjugated torus image of the universal point. -/
def universalTransport [IsAffine z.rep.a.torus.toGrp.X.left] (g : OverAdeles F G) :
    Lie.AffinePoints G (UniversalRing z) :=
  (Lie.affineMap G Algebra.TensorProduct.includeLeft g)⁻¹ *
    e.ψ.toFun (universalStructure z) (universalPoint z ≫ z.rep.a.inclusion.hom.hom) *
      Lie.affineMap G Algebra.TensorProduct.includeLeft g

theorem affineMap_universalTransport [IsAffine z.rep.a.torus.toGrp.X.left] (g : OverAdeles F G)
    (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    Lie.affineMap G (specialize t) (universalTransport (e := e) g) =
      g⁻¹ * e.torusMap z t * g := by
  have h1 : Lie.affineMap G (specialize t)
      (Lie.affineMap G (Algebra.TensorProduct.includeLeft : B →ₐ[F] UniversalRing z) g) = g := by
    rw [← Lie.affineMap_comp, specialize_comp_includeLeft, Lie.affineMap_id]
  have hcomp : (specialize t).comp
      ((Algebra.TensorProduct.includeLeft : B →ₐ[F] UniversalRing z).comp
        (Algebra.TensorProduct.includeLeft : K →ₐ[F] B)) = Algebra.TensorProduct.includeLeft := by
    rw [← AlgHom.comp_assoc, specialize_comp_includeLeft, AlgHom.id_comp]
  have ha : (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (specialize t)).op ≫
      universalStructure z = RegularDatum.adelicStructure F := by
    rw [← Functor.map_comp, ← op_comp]
    exact congrArg (fun f => (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom f).op) hcomp
  have h2 : Lie.affineMap G (specialize t)
      (e.ψ.toFun (universalStructure z) (universalPoint z ≫ z.rep.a.inclusion.hom.hom)) =
      e.torusMap z t := by
    rw [Lie.affineMap_apply, ← e.ψ.naturality, ha, ← Category.assoc]
    have hω := affineMap_universalPoint t
    rw [Lie.affineMap_apply] at hω
    rw [hω]
    rfl
  rw [universalTransport, map_mul, map_mul, map_inv, h1, h2]

/-- An `F`-linear functional `F̄ ⊗ 𝔸 → 𝔸` that is `𝔸`-linear and retracts `a ↦ 1 ⊗ a`. -/
theorem exists_adelicRetraction :
    ∃ Λ : B →ₗ[F] Adeles F, (∀ c : Adeles F, Λ (1 ⊗ₜ c) = c) ∧
      ∀ (b : B) (c : Adeles F), Λ (b * 1 ⊗ₜ c) = Λ b * c := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)
  refine ⟨(TensorProduct.lid F (Adeles F)).toLinearMap ∘ₗ l.rTensor (Adeles F), fun c => ?_,
    fun b c => ?_⟩
  · simp [hl]
  · induction b using TensorProduct.inductionOn with
    | tmul k a => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add b b' hb hb' => simp only [add_mul, map_add, hb, hb']

theorem continuous_transportHom [IsAffine G.X.left] [IsAffine z.rep.a.torus.toGrp.X.left]
    (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) :
    Continuous (transportHom hG hg) := by
  apply (G.continuous_affinePoints_iff _ _).mpr
  intro a
  obtain ⟨Λ, hΛ1, hΛmul⟩ := exists_adelicRetraction (F := F)
  set p := G.affinePointEvaluation (CommAlgCat.of F (UniversalRing z))
    (universalTransport (e := e) g) a
  have key : ∀ t, G.affinePointEvaluation _ (transportHom hG hg t) a = Λ (specialize t p) := by
    intro t
    rw [← hΛ1 (G.affinePointEvaluation _ (transportHom hG hg t) a)]
    congr 1
    have h1 : G.affinePointEvaluation (CommAlgCat.of F B)
        (TensorGaloisPoint.extend F K (Adeles F) G (transportHom hG hg t)) a =
        1 ⊗ₜ G.affinePointEvaluation _ (transportHom hG hg t) a :=
      G.affinePointEvaluation_map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : Adeles F →ₐ[F] B))
        (transportHom hG hg t) a
    have h2 : G.affinePointEvaluation (CommAlgCat.of F B)
        (Lie.affineMap G (specialize t) (universalTransport (e := e) g)) a = specialize t p :=
      G.affinePointEvaluation_map (CommAlgCat.ofHom (specialize t))
        (universalTransport (e := e) g) a
    rw [← h1, ← h2, extend_transportHom, affineMap_universalTransport]
  have hcont : ∀ q : UniversalRing z, Continuous fun t => Λ (specialize t q) := by
    intro q
    induction q using TensorProduct.inductionOn with
    | tmul b h =>
      have hb : ∀ t, Λ (specialize t (b ⊗ₜ h)) = Λ b *
          GroupScheme.affinePointEvaluation z.rep.a.torus.toGrp _ t h := by
        intro t
        rw [specialize, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          Algebra.TensorProduct.includeRight_apply, hΛmul, GaloisPoint.coordinates_apply]
      simp only [hb]
      exact continuous_const.mul
        (GroupScheme.continuous_affinePointEvaluation z.rep.a.torus.toGrp
          (CommAlgCat.of F (Adeles F)) h)
    | add q q' hq hq' =>
      have hsum : (fun t => Λ (specialize t (q + q'))) =
          fun t => Λ (specialize t q) + Λ (specialize t q') :=
        funext fun t => by rw [map_add, map_add]
      rw [hsum]
      exact hq.add hq'
  simpa only [key] using hcont p

/-- A conjugator identifies the adelic torus with the centralizer, as topological groups. -/
def centralizerEquiv [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine z.rep.a.torus.toGrp.X.left] [LocallyOfFiniteType z.rep.a.torus.toGrp.X.hom]
    (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) :
    AdelicGroupPoints F z.rep.a.torus.toGrp ≃ₜ* twistedCentralizer (MonoidHom.id _) x :=
  let f : AdelicGroupPoints F z.rep.a.torus.toGrp →* twistedCentralizer (MonoidHom.id _) x :=
    (transportHom hG hg).codRestrict _ (transportHom_mem hG hg)
  have hinj : Function.Injective f := fun _ _ h =>
    transportHom_injective hG hg (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := fun c => by
    obtain ⟨t, ht⟩ := transportHom_surjective hG hg c
    exact ⟨t, Subtype.ext ht⟩
  have hcont : Continuous f := (continuous_transportHom hG hg).subtype_mk _
  have hclosed : IsClosed (twistedCentralizer (MonoidHom.id (AdelicGroupPoints F G))
      x : Set (AdelicGroupPoints F G)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id x
  have : LocallyCompactSpace (twistedCentralizer
      (MonoidHom.id (AdelicGroupPoints F G)) x) := hclosed.locallyCompactSpace
  have hopen : IsOpenMap f := f.isOpenMap_of_sigmaCompact hsurj hcont
  { MulEquiv.ofBijective f ⟨hinj, hsurj⟩ with
    continuous_toFun := hcont
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      have h := (Equiv.ofBijective f ⟨hinj, hsurj⟩).image_eq_preimage_symm U
      exact h ▸ hopen U hU }

theorem centralizerEquiv_apply [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine z.rep.a.torus.toGrp.X.left] [LocallyOfFiniteType z.rep.a.torus.toGrp.X.hom]
    (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    (centralizerEquiv hG hg t).val = transportHom hG hg t := rfl

theorem conj_extend_centralizerEquiv [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine z.rep.a.torus.toGrp.X.left] [LocallyOfFiniteType z.rep.a.torus.toGrp.X.hom]
    (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    g * TensorGaloisPoint.extend F K (Adeles F) G (centralizerEquiv hG hg t).val * g⁻¹ =
      e.torusMap z t := by
  rw [centralizerEquiv_apply, extend_transportHom]
  group

end Continuity

section Uniqueness

variable {x : AdelicGroupPoints F G} {g g' : OverAdeles F G}

/-- Two conjugators of the same point differ by an element commuting with the geometric
representative, hence by a point of the commutative torus, so they conjugate the torus image
in the same way. -/
theorem conj_torusMap_congr
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z))
    (hg' : g' * TensorGaloisPoint.extend F K (Adeles F) G x * g'⁻¹ =
      geometricDiagonal F G (e.point z)) (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    g'⁻¹ * e.torusMap z t * g' = g⁻¹ * e.torusMap z t * g := by
  set X := TensorGaloisPoint.extend F K (Adeles F) G x
  set D := geometricDiagonal F G (e.point z)
  have hc : (g' * g⁻¹) * D = D * (g' * g⁻¹) := by
    calc (g' * g⁻¹) * D = (g' * g⁻¹) * (g * X * g⁻¹) := by rw [hg]
      _ = (g' * X * g'⁻¹) * (g' * g⁻¹) := by group
      _ = D * (g' * g⁻¹) := by rw [hg']
  obtain ⟨w, hw⟩ := ((e.datum z).commute_geometricPoint_iff z.rep.centralizer _).1 hc
  have hw' : (e.datum z).torusImage w = g' * g⁻¹ := hw
  have hcomm := (e.datum z).torusImage_commute w
    (TensorGaloisPoint.extend F K (Adeles F) z.rep.a.torus.toGrp t)
  rw [torusMap_eq]
  set a := (e.datum z).torusImage w
  set b := (e.datum z).torusImage
    (TensorGaloisPoint.extend F K (Adeles F) z.rep.a.torus.toGrp t)
  have hg'' : g' = a * g := by rw [hw']; group
  rw [hg'']
  calc (a * g)⁻¹ * b * (a * g) = g⁻¹ * a⁻¹ * (b * a) * g := by group
    _ = g⁻¹ * a⁻¹ * (a * b) * g := by rw [hcomm]
    _ = g⁻¹ * b * g := by group

/-- The transport does not depend on the conjugator. -/
theorem transportHom_congr [IsAffine G.X.left] (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z))
    (hg' : g' * TensorGaloisPoint.extend F K (Adeles F) G x * g'⁻¹ =
      geometricDiagonal F G (e.point z)) :
    transportHom hG hg' = transportHom hG hg :=
  MonoidHom.ext fun t => TensorGaloisPoint.extend_injective F K (Adeles F) G (by
    rw [extend_transportHom, extend_transportHom]
    exact conj_torusMap_congr hg hg' t)

/-- Two conjugators of the same point give the same identification. -/
theorem centralizerEquiv_congr [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine z.rep.a.torus.toGrp.X.left] [LocallyOfFiniteType z.rep.a.torus.toGrp.X.hom]
    (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z))
    (hg' : g' * TensorGaloisPoint.extend F K (Adeles F) G x * g'⁻¹ =
      geometricDiagonal F G (e.point z)) :
    centralizerEquiv hG hg' = centralizerEquiv hG hg :=
  DFunLike.ext _ _ fun t => Subtype.ext (by
    rw [centralizerEquiv_apply, centralizerEquiv_apply, transportHom_congr hG hg hg'])

/-- A conjugator of `x`, multiplied by the extension of `k`, conjugates `k⁻¹ x k`. -/
theorem conj_extend_twistedConj
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (k : AdelicGroupPoints F G) :
    (g * TensorGaloisPoint.extend F K (Adeles F) G k) *
        TensorGaloisPoint.extend F K (Adeles F) G (twistedConj (MonoidHom.id _) k x) *
        (g * TensorGaloisPoint.extend F K (Adeles F) G k)⁻¹ =
      geometricDiagonal F G (e.point z) := by
  rw [twistedConj_apply, MonoidHom.id_apply, map_mul, map_mul, map_inv, ← hg]
  group

/-- The identification at `k⁻¹ x k` is the identification at `x` followed by conjugation. -/
theorem centralizerEquiv_twistedConj [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine z.rep.a.torus.toGrp.X.left] [LocallyOfFiniteType z.rep.a.torus.toGrp.X.hom]
    (hG : IsConnectedReductive G)
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z)) (k : AdelicGroupPoints F G) :
    ⇑(centralizerEquiv hG (conj_extend_twistedConj hg k)) =
      ⇑(BaseChange.twistedCentralizerConj (MonoidHom.id _) x k) ∘ ⇑(centralizerEquiv hG hg) :=
  funext fun t => Subtype.ext (by
    rw [Function.comp_apply, BaseChange.twistedCentralizerConj_apply_coe, centralizerEquiv_apply,
      centralizerEquiv_apply]
    apply TensorGaloisPoint.extend_injective F K (Adeles F) G
    rw [map_mul, map_mul, map_inv, extend_transportHom, extend_transportHom]
    group)

end Uniqueness

end InnerIdentification

end Langlands.Stabilization.Elliptic
