import Langlands.GroupScheme.Loop.PositiveQuotient
import Langlands.Geometry.FormalGroup.FlatPointDescent
import Langlands.GroupScheme.Lie.GroupAlgebraCoordinates

/-! # Descending the boundary into the functor of framed torsors -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

namespace PositiveQuotient

open Langlands.GroupScheme.Lie

variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [Smooth G.X.hom] {f : G ⟶ H}

local notation "κ" => CommRingCat.of K

variable {Q : GroupScheme (Spec (CommRingCat.of K))} (P : PositiveQuotient f Q)
  (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
  {A B C : CommAlgCat.{u} K}

private def cl (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) [Smooth G.X.hom]
    {A : CommAlgCat.{u} K} (x : (loop (k := κ) G).obj A) : Grassmannian (k := κ) G A :=
  Quotient.mk _ (ofLoop (k := κ) G x)

private theorem map_cl (i : A ⟶ B) (x : (loop (k := κ) G).obj A) :
    mapGrassmannian (k := κ) G i (cl G x) = cl G ((loop (k := κ) G).map i x) :=
  Quotient.sound (ofLoop_map_rel (k := κ) G i x)

private theorem cl_eq (x y : (loop (k := κ) G).obj A) :
    cl G x = cl G y ↔ x⁻¹ * y ∈ integral (k := κ) G A :=
  (Quotient.eq).trans (ofLoop_rel_iff (k := κ) G x y)

private theorem cl_eq_one (x : (loop (k := κ) G).obj A) :
    cl G x = cl G (A := A) 1 ↔ x ∈ integral (k := κ) G A := by
  rw [eq_comm, cl_eq, inv_one, one_mul]

private def boundary (y : (positive (k := κ) H).obj A) : Grassmannian (k := κ) G A :=
  cl G (back f hf A y)

private theorem boundary_map (i : A ⟶ B) (y : (positive (k := κ) H).obj A) :
    mapGrassmannian (k := κ) G i (boundary hf y) =
      boundary hf ((positive (k := κ) H).map i y) := by
  unfold boundary
  rw [map_cl, back_map]

private theorem boundary_mul (L : PicardLaw (k := κ) G) (y z : (positive (k := κ) H).obj A) :
    letI := L.group A
    boundary hf (y * z) = boundary hf y * boundary hf z := by
  let := L.group A
  unfold boundary
  rw [map_mul]
  exact L.loop_mul A _ _

section Affine

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

include P in
private theorem boundary_eq (y z : (positive (k := κ) H).obj A) :
    boundary hf y = boundary hf z ↔ P.q.app A y = P.q.app A z := by
  unfold boundary
  rw [cl_eq, ← map_inv, ← map_mul, ← inv_mul_eq_one, ← map_inv, ← map_mul, P.ker_iff hf A]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, (integrality (k := κ) H A).1 ?_⟩
    change (inclusion (k := κ) H).app A (G.affinePointsTarget f ((disc κ).obj A) x) = _
    refine (DFunLike.congr_fun (G.affinePointsTarget_naturality f ((restrict κ).app A)) x).trans ?_
    exact (congrArg (G.affinePointsTarget f ((punctured κ).obj A)) hx).trans (back_spec hf _)
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change G.affinePointsTarget f ((disc κ).obj A) x = _ at hx
    rw [← hx, back_image]

end Affine

section Map

variable [Smooth H.X.hom] {p : grassmannian (k := CommRingCat.of K) G ⟶
  grassmannian (k := CommRingCat.of K) H}

private theorem boundary_ker (hp : IsLoopMap f p) (y : (positive (k := κ) H).obj A) :
    p.app A (boundary hf y) = cl H (A := A) 1 := by
  refine (hp A (back f hf A y)).trans ?_
  change cl H (G.affinePointsTarget f ((punctured κ).obj A) (back f hf A y)) = _
  exact (cl_eq_one (G := H) (A := A) _).mpr ⟨y, (back_spec hf y).symm⟩

private theorem ker_cl (hp : IsLoopMap f p) (g : (loop (k := κ) G).obj A)
    (hg : p.app A (cl G g) = cl H (A := A) 1) :
    ∃ y : (positive (k := κ) H).obj A, boundary hf y = cl G g := by
  have h : cl H (G.affinePointsTarget f ((punctured κ).obj A) g) = cl H (A := A) 1 :=
    (hp A g).symm.trans hg
  obtain ⟨y, hy⟩ := (cl_eq_one _).mp h
  refine ⟨y, congrArg (cl G (A := A)) ?_⟩
  exact (bijective_loops f hf A).injective ((back_spec hf y).trans hy)

end Map

omit [Smooth G.X.hom] in
private theorem gm_comp (i : A ⟶ B) (j : B ⟶ C) (x : Grassmannian (k := κ) G A) :
    mapGrassmannian (k := κ) G j (mapGrassmannian (k := κ) G i x) =
      mapGrassmannian (k := κ) G (i ≫ j) x :=
  (ConcreteCategory.congr_hom ((grassmannian (k := κ) G).map_comp i j) x).symm

private theorem qm_comp (i : A ⟶ B) (j : B ⟶ C) (x : Q.affinePointFunctor.obj A) :
    Q.affinePointFunctor.map j (Q.affinePointFunctor.map i x) =
      Q.affinePointFunctor.map (i ≫ j) x :=
  (ConcreteCategory.congr_hom (Q.affinePointFunctor.map_comp i j) x).symm

omit [Smooth G.X.hom] in
private theorem q_nat (i : A ⟶ B) (y : (positive (k := κ) H).obj A) :
    P.q.app B ((positive (k := κ) H).map i y) = Q.affinePointFunctor.map i (P.q.app A y) :=
  ConcreteCategory.congr_hom (P.q.naturality i) y

private structure Realization (P : PositiveQuotient f Q)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f)) where
  val {A : CommAlgCat.{u} K} : Q.affinePointFunctor.obj A → Grassmannian (k := κ) G A
  natural {A B : CommAlgCat.{u} K} (i : A ⟶ B) (z : Q.affinePointFunctor.obj A) :
    mapGrassmannian (k := κ) G i (val z) = val (Q.affinePointFunctor.map i z)
  lift {A : CommAlgCat.{u} K} (z : Q.affinePointFunctor.obj A) :
    ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), i.hom.toRingHom.FaithfullyFlat ∧
      ∃ y : (positive (k := κ) H).obj B, P.q.app B y = Q.affinePointFunctor.map i z ∧
        val (Q.affinePointFunctor.map i z) = boundary hf y

section Universal

variable [IsAffineHom Q.X.hom]

private def coords (z : Q.affinePointFunctor.obj A) : coordinateAlgebra Q ⟶ A :=
  CommAlgCat.ofHom (pointCoordinates Q (A := A) z)

private def universalPoint (Q : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom Q.X.hom] :
    Q.affinePointFunctor.obj (coordinateAlgebra Q) :=
  (pointCoordinates Q (A := coordinateAlgebra Q)).symm (AlgHom.id K _)

private theorem point_eval (z : Q.affinePointFunctor.obj A) :
    Q.affinePointFunctor.map (coords (Q := Q) z) (universalPoint Q) = z := by
  apply (pointCoordinates Q (A := A)).injective
  refine (pointCoordinates_naturality Q (coords (Q := Q) z).hom (universalPoint Q)).trans ?_
  unfold universalPoint
  rw [Equiv.apply_symm_apply]
  rfl

private theorem coords_map (i : A ⟶ B) (z : Q.affinePointFunctor.obj A) :
    coords (Q := Q) (Q.affinePointFunctor.map i z) = coords (Q := Q) z ≫ i :=
  CommAlgCat.hom_ext (pointCoordinates_naturality Q i.hom z)

open Langlands.FormalGroup.ModuleLaw in
private theorem realize_of_universal {E : CommAlgCat.{u} K} (i : coordinateAlgebra Q ⟶ E)
    (hi : i.hom.toRingHom.FaithfullyFlat) (y : (positive (k := κ) H).obj E)
    (hy : P.q.app E y = Q.affinePointFunctor.map i (universalPoint Q))
    (x : Grassmannian (k := κ) G (coordinateAlgebra Q))
    (hx : mapGrassmannian (k := κ) G i x = boundary hf y) : Nonempty (Realization P hf) := by
  let v {A : CommAlgCat.{u} K} (z : Q.affinePointFunctor.obj A) :=
    mapGrassmannian (k := κ) G (coords (Q := Q) z) x
  have hv : ∀ {A B : CommAlgCat.{u} K} (a : A ⟶ B) (z : Q.affinePointFunctor.obj A),
      mapGrassmannian (k := κ) G a (v z) = v (Q.affinePointFunctor.map a z) := by
    intro A B a z
    unfold v
    rw [gm_comp, coords_map]
  refine ⟨⟨@v, @hv, ?_⟩⟩
  intro A z
  let t := coords (Q := Q) z
  let a := pushoutInl t i
  let b := pushoutInr t i
  have hab : t ≫ a = i ≫ b := pushout_comm t i
  refine ⟨_, a, pushoutInl_faithfullyFlat t i hi, (positive (k := κ) H).map b y, ?_, ?_⟩
  · rw [q_nat, hy, qm_comp, ← hab, ← qm_comp]
    exact congrArg (Q.affinePointFunctor.map a) (point_eval z)
  · rw [← hv]
    change mapGrassmannian (k := κ) G a (mapGrassmannian (k := κ) G t x) = _
    rw [gm_comp, hab, ← gm_comp, hx, boundary_map]

end Universal

section Construct

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffineHom Q.X.hom] [LocallyOfFiniteType Q.X.hom]

private theorem realize
    (desc : ∀ {A B : CommAlgCat.{u} K} [IsNoetherianRing A] [IsNoetherianRing B] (i : A ⟶ B),
      i.hom.toRingHom.FaithfullyFlat → ∀ (g : (loop (k := κ) G).obj B),
        (∀ (C : CommAlgCat.{u} K) (a b : B ⟶ C), i ≫ a = i ≫ b →
          mapGrassmannian (k := κ) G a (cl G g) = mapGrassmannian (k := κ) G b (cl G g)) →
        ∃ x : Grassmannian (k := κ) G A, mapGrassmannian (k := κ) G i x = cl G g) :
    Nonempty (Realization P hf) := by
  have : Algebra.FiniteType K (coordinateAlgebra Q) := coordinateAlgebraFiniteType Q
  have : IsNoetherianRing (coordinateAlgebra Q) :=
    Algebra.FiniteType.isNoetherianRing K (coordinateAlgebra Q)
  obtain ⟨B, hB, i, hi, y, hy⟩ := P.cover (coordinateAlgebra Q) (universalPoint Q)
  have h : ∀ (C : CommAlgCat.{u} K) (a b : B ⟶ C), i ≫ a = i ≫ b →
      mapGrassmannian (k := κ) G a (boundary hf y) = mapGrassmannian (k := κ) G b (boundary hf y) := by
    intro C a b hab
    rw [boundary_map, boundary_map, boundary_eq P hf, q_nat, q_nat, hy, qm_comp, qm_comp, hab]
  obtain ⟨x, hx⟩ := desc i hi (back f hf B y) h
  exact realize_of_universal P hf i hi y hy x hx

end Construct

namespace Realization

variable {P hf} (D : Realization P hf)

include D in
private theorem lift_two (z w : Q.affinePointFunctor.obj A) :
    ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), i.hom.toRingHom.FaithfullyFlat ∧
      ∃ y u : (positive (k := κ) H).obj B, P.q.app B y = Q.affinePointFunctor.map i z ∧
        P.q.app B u = Q.affinePointFunctor.map i w := by
  obtain ⟨B, i, hi, y, hy, _⟩ := D.lift z
  obtain ⟨C, j, hj, u, hu, _⟩ := D.lift (Q.affinePointFunctor.map i w)
  refine ⟨C, i ≫ j, RingHom.FaithfullyFlat.stableUnderComposition _ _ hi hj,
    (positive (k := κ) H).map j y, u, ?_, hu.trans (qm_comp i j w)⟩
  rw [q_nat, hy, qm_comp]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (sep : ∀ {A B : CommAlgCat.{u} K} (i : A ⟶ B), Function.Injective i.hom →
    Function.Injective (mapGrassmannian (k := CommRingCat.of K) G i))

include sep

private theorem val_q (y : (positive (k := κ) H).obj A) :
    D.val (P.q.app A y) = boundary hf y := by
  obtain ⟨B, i, hi, u, hu, hv⟩ := D.lift (P.q.app A y)
  apply sep i hi.injective
  rw [D.natural, hv, boundary_map, boundary_eq P hf, q_nat]
  exact hu

private theorem injective (A : CommAlgCat.{u} K) :
    Function.Injective (D.val (A := A)) := by
  intro z w h
  obtain ⟨B, i, hi, y, u, hy, hu⟩ := D.lift_two z w
  have e := congrArg (mapGrassmannian (k := κ) G i) h
  rw [D.natural, D.natural, ← hy, ← hu, D.val_q sep, D.val_q sep, boundary_eq P hf] at e
  exact AffinePointDescent.affinePointMap_injective Q i hi (hy.symm.trans (e.trans hu))

private theorem mul (L : PicardLaw (k := κ) G) (z w : Q.affinePointFunctor.obj A) :
    letI := L.group A
    D.val (z * w) = D.val z * D.val w := by
  let := L.group A
  obtain ⟨B, i, hi, y, u, hy, hu⟩ := D.lift_two z w
  let := L.group B
  apply sep i hi.injective
  rw [D.natural, L.natural, D.natural, D.natural, map_mul, ← hy, ← hu, ← map_mul,
    D.val_q sep, D.val_q sep, D.val_q sep, boundary_mul hf L]

private theorem descend_point (i : A ⟶ B) (hi : i.hom.toRingHom.FaithfullyFlat)
    (x : Grassmannian (k := κ) G A) (z : Q.affinePointFunctor.obj B)
    (hz : D.val z = mapGrassmannian (k := κ) G i x) : x ∈ Set.range D.val := by
  have h : ∀ (C : CommAlgCat.{u} K) (a b : B ⟶ C), i ≫ a = i ≫ b →
      Q.affinePointMap a z = Q.affinePointMap b z := by
    intro C a b hab
    apply D.injective sep C
    change D.val (Q.affinePointFunctor.map a z) = D.val (Q.affinePointFunctor.map b z)
    rw [← D.natural, ← D.natural, hz, gm_comp, gm_comp, hab]
  obtain ⟨w, hw⟩ := AffinePointDescent.exists_affinePointMap_eq Q i hi z h
  refine ⟨w, sep i hi.injective ?_⟩
  exact (D.natural i w).trans ((congrArg D.val hw).trans hz)

variable [Smooth H.X.hom] {p : grassmannian (k := CommRingCat.of K) G ⟶
  grassmannian (k := CommRingCat.of K) H}

omit sep [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Smooth G.X.hom] [Smooth H.X.hom] in
private theorem map_kernel (p : grassmannian (k := κ) G ⟶ grassmannian (k := κ) H)
    (i : A ⟶ B) (x : Grassmannian (k := κ) G A) :
    mapGrassmannian (k := κ) H i (p.app A x) = p.app B (mapGrassmannian (k := κ) G i x) :=
  (ConcreteCategory.congr_hom (p.naturality i) x).symm

omit sep [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem in_kernel (hp : IsLoopMap f p)
    (sepH : ∀ {A B : CommAlgCat.{u} K} (i : A ⟶ B), Function.Injective i.hom →
      Function.Injective (mapGrassmannian (k := κ) H i)) (z : Q.affinePointFunctor.obj A) :
    p.app A (D.val z) = cl H (A := A) 1 := by
  obtain ⟨B, i, hi, y, _, hy⟩ := D.lift z
  apply sepH i hi.injective
  rw [map_kernel, D.natural, hy, map_cl, map_one]
  exact boundary_ker hf hp y

private theorem of_kernel (hp : IsLoopMap f p)
    (loc : ∀ {A : CommAlgCat.{u} K} (x : Grassmannian (k := κ) G A),
      ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), i.hom.toRingHom.FaithfullyFlat ∧
        ∃ g : (loop (k := κ) G).obj B, mapGrassmannian (k := κ) G i x = cl G g)
    (x : Grassmannian (k := κ) G A) (hx : p.app A x = cl H (A := A) 1) : x ∈ Set.range D.val := by
  obtain ⟨B, i, hi, g, hg⟩ := loc x
  have h : p.app B (cl G g) = cl H (A := B) 1 := by
    rw [← hg, ← map_kernel, hx, map_cl, map_one]
  obtain ⟨y, hy⟩ := ker_cl hf hp g h
  exact D.descend_point sep i hi x (P.q.app B y) ((D.val_q sep y).trans (hy.trans hg.symm))

end Realization

variable [Smooth H.X.hom] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffineHom Q.X.hom] [LocallyOfFiniteType Q.X.hom]

include P hf in
/-- Descend the positive-loop quotient to the kernel on classes of framed torsors.
Effective descent of loop classes is needed only for Noetherian algebras. -/
theorem kernelPresentation (L : PicardLaw (k := κ) G)
    (p : grassmannian (k := κ) G ⟶ grassmannian (k := κ) H) (hp : IsLoopMap f p)
    (sepG : ∀ {A B : CommAlgCat.{u} K} (i : A ⟶ B), Function.Injective i.hom →
      Function.Injective (mapGrassmannian (k := κ) G i))
    (sepH : ∀ {A B : CommAlgCat.{u} K} (i : A ⟶ B), Function.Injective i.hom →
      Function.Injective (mapGrassmannian (k := κ) H i))
    (loc : ∀ {A : CommAlgCat.{u} K} (x : Grassmannian (k := κ) G A),
      ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), i.hom.toRingHom.FaithfullyFlat ∧
        ∃ g : (loop (k := κ) G).obj B, mapGrassmannian (k := κ) G i x =
          Quotient.mk _ (ofLoop (k := κ) G g))
    (desc : ∀ {A B : CommAlgCat.{u} K} [IsNoetherianRing A] [IsNoetherianRing B] (i : A ⟶ B),
      i.hom.toRingHom.FaithfullyFlat → ∀ (g : (loop (k := κ) G).obj B),
        let y : Grassmannian (k := κ) G B := Quotient.mk _ (ofLoop (k := κ) G g)
        (∀ (C : CommAlgCat.{u} K) (a b : B ⟶ C), i ≫ a = i ≫ b →
          mapGrassmannian (k := κ) G a y = mapGrassmannian (k := κ) G b y) →
        ∃ x : Grassmannian (k := κ) G A, mapGrassmannian (k := κ) G i x = y) :
    Nonempty (KernelPresentation L p Q) := by
  obtain ⟨D⟩ := realize P hf desc
  refine ⟨{
    incl := fun A => by
      let := L.group A
      exact MonoidHom.mk' (D.val (A := A)) (D.mul sepG L)
    natural := fun i x => D.natural i x
    injective := D.injective sepG
    range := ?_ }⟩
  intro A x
  constructor
  · rintro ⟨z, rfl⟩
    exact D.in_kernel hp sepH z
  · exact D.of_kernel sepG hp loc x

end PositiveQuotient

end Langlands.GroupScheme.Loop
