import Langlands.Endoscopy.Real.ProductRealRotationTraceSquares
import Langlands.Endoscopy.Real.ProductRealRotationModel

/-! # Reordering real planes to realize the regular square in a fixed Cartan -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (Half full special)
open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z y : PairSigns m} {e : Chart d z} {j : Chart d y}
  {hn : s.NO = 2 * (m + 1)}

/-- Change the order of the real coordinates and the plane signs together. -/
def reorderChart (e : Chart d z) (p : Equiv.Perm (Half m)) : Chart d (z ∘ p) where
  coord := e.coord.trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℂ) p.symm)
  isometry x y := by
    rw [← e.isometry]
    exact Equiv.sum_comp p (fun i => 2 * ((z i : ℤ) : ℝ) * (e.coord x i * star (e.coord y i)).re)

theorem reorderChart_rotate (e : Chart d z) (p : Equiv.Perm (Half m)) (u : CompactElliptic m) :
    (reorderChart e p).rotate (u ∘ p) = e.rotate u := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply (reorderChart e p).coord.injective
  funext i
  rw [Chart.rotate_apply]
  exact (e.rotate_apply u x (p i)).symm

namespace Frame.RotationModel
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s}
  {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e)

local notation "H" => R.cartanSubgroup 𝔥

/-- Embedding of the norm-one subgroup into the full orthogonal group. -/
def normOneInclusion (M : F.RotationModel hc ht hn e) : R.zeroGroup →* full m d :=
  (special m d).subtype.comp M.iso.toMonoidHom

theorem isEmbedding_normOneInclusion (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) :
    Topology.IsEmbedding M.normOneInclusion := by
  let f : R.zeroGroup ≃ₜ special m d := ⟨M.iso.toEquiv,hm,hm'⟩
  exact Topology.IsEmbedding.subtypeVal.comp f.isEmbedding

theorem mem_range_normOneInclusion {x : full m d} : x ∈ Set.range M.normOneInclusion ↔
    (EvenOrthogonal.det m d x).val = 1 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact congrArg Units.val (show EvenOrthogonal.det m d (M.iso g).val = 1 from (M.iso g).property)
  · intro h
    let a : special m d := ⟨x,show EvenOrthogonal.det m d x = 1 from Units.ext h⟩
    exact ⟨M.iso.symm a,congrArg Subtype.val (M.iso.apply_symm_apply a)⟩

theorem exists_ordered_chart (y : RotationSigns z) :
    ∃ (j : Chart d y.val) (p : Half m ≃ Index s), ∀ t : H,
      M.normOneInclusion t.val = j.rotate (F.toTorus hc ht t ∘ p) := by
  obtain ⟨r,hr⟩ := exists_planeOrder hn y.property
  let q := planeOrder hn (r,fun _ => false)
  change z ∘ q = y.val at hr
  rw [← hr]
  refine ⟨reorderChart e q,q.trans (chamberOrder hn),fun t => ?_⟩
  change (M.iso t.val).val = _
  rw [M.on_cartan]
  exact (reorderChart_rotate e q (F.toTorus hc ht t ∘ chamberOrder hn)).symm

variable (hind : LinearIndependent ℝ F.form) (p : Half m ≃ Index s)
  (hj : ∀ t : R.cartanSubgroup 𝔥, M.normOneInclusion t.val = j.rotate (F.toTorus hc ht t ∘ p))

include hind hj in
theorem exists_normOneInclusion_rotate (u : CompactElliptic m) :
    ∃ t : H, M.normOneInclusion t.val = j.rotate u ∧ F.toTorus hc ht t = u ∘ p.symm := by
  obtain ⟨t,ht'⟩ := F.toTorus_surjective hc ht hind (u ∘ p.symm)
  have ha : (F.toTorus hc ht t ∘ p) = u := funext fun i => by
    rw [ht',Function.comp_apply,Function.comp_apply,p.symm_apply_apply]
  exact ⟨t,(hj t).trans (congrArg j.rotate ha),ht'⟩

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)] (hP : R.IsCartanPositiveSystem 𝔥 P)

include hP hind hj in
theorem exists_regular_twistedSquare (J : ComplexChart j) {u : CompactElliptic m}
    (hu : u ∈ squareSimpleCoordinates m) :
    ∃ t : H, (j.rotate u * J.realMirror) ^ 2 = M.normOneInclusion t.val ∧ R.IsRegular (t.val : G) := by
  obtain ⟨t,he,ht'⟩ := M.exists_normOneInclusion_rotate hind p hj (u * compactReflection m u)
  refine ⟨t,?_,(F.regular_iff_denominator hc ht hP t).mpr ?_⟩
  · rw [he,sq,mul_assoc,← mul_assoc J.realMirror,J.realMirror_rotate,mul_assoc _ J.realMirror,
      J.realMirror_sq,mul_one,map_mul]
  · rw [← F.coords_toTorus hc ht,ht']
    exact denominator_twistedSquare hn p.symm hu

end Frame.RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
