import Langlands.Endoscopy.SimultaneousTransfer.NormConjugate
import Langlands.Endoscopy.SimultaneousTransfer.NormOpen
import Langlands.AlgebraicGeometry.PointTopology.DenseRationalFamily

/-! # Extending rationality of conjugation from an analytic neighborhood -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] {G T : GroupScheme (Spec (CommRingCat.of F))}
local notation "Kbar" => AlgebraicClosure F
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)
local notation "extK" => rationalExtend F (AlgebraicClosure F)
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Ground-field points whose geometric conjugates by `z` are again rational. -/
def rationalConjDomain (z : rationalPoints (geometricGroup G)) : Set (rationalPoints G) :=
  {h | ∃ r, up G r = z * up G h * z⁻¹}

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem extend_equality [IsAffine T.X.left] [Smooth T.X.hom] [IsIntegral T.X.left]
    [IsAffineHom G.X.hom] (f g : geometricGroup T ⟶ geometricGroup G)
    (h : ∀ᶠ x in 𝓝 (1 : rationalPoints T), rationalPoints.map f (extK T x) =
      rationalPoints.map g (extK T x)) (x : rationalPoints T) :
    rationalPoints.map f (extK T x) = rationalPoints.map g (extK T x) := by
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp h
  have hd := (rationalLocalDensity F T.X).2 U ho ⟨1, hx⟩
  have hd' : HasDenseRationalPointFamily (fun t : U =>
      geometricRationalPoint (K := Kbar) T.X t.val) := by
    have hpre := hd.preimage
      (pullback.fst T.X.hom (Spec.map (CommRingCat.ofHom (algebraMap F Kbar)))).isOpenMap
    apply Dense.mono _ hpre
    rintro y ⟨t, ht, he⟩
    refine Set.mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
    rw [range_geometricRationalPoint]
    exact ⟨_, he⟩
  have : Smooth (geometricGroup T).X.hom := by
    change Smooth (pullback.snd T.X.hom (toAlgebraicClosure F)); infer_instance
  have : IsReduced ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F Kbar)))).obj T.X).left := by
    exact Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      Kbar _ (geometricGroup T).X.hom
  have : IsSeparated (geometricGroup G).X.hom := by
    change IsSeparated (pullback.snd G.X.hom (toAlgebraicClosure F)); infer_instance
  have he : f.hom.hom = g.hom.hom := by
    apply hom_ext_of_denseRationalPointFamily _ hd'
    intro t
    have hh := hu t.property
    change rationalPoints.map f (extK T t.val) = rationalPoints.map g (extK T t.val) at hh
    rw [rationalExtend_eq_baseChangeBasePoint] at hh
    rw [← geometricRationalPointHom_apply]
    exact hh
  simp only [rationalPoints.map_apply, he]

variable [IsAffine G.X.left] [IsAffineHom G.X.hom] [CharZero F]

/-- On the neutral centralizer, rationality near one implies rationality everywhere. -/
theorem RegularModel.rationalConjDomain_of_near {α : G ≅ G} {p : rationalPoints G}
    (m : RegularModel α p) (z : rationalPoints (geometricGroup G))
    (h : ∀ᶠ a in 𝓝 (1 : neutralPoints m.i), a.val ∈ rationalConjDomain z) :
    ∀ a : neutralPoints m.i, a.val ∈ rationalConjDomain z := by
  let T := identityComponent m.Z
  let i : T ⟶ G := identityComponentι m.Z ≫ m.i
  let : Smooth T.X.hom := m.torus.smooth
  let : IsIntegral T.X.left := m.torus.isIntegral
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  let : TopologicalSpace (rationalPoints T) := rationalPointTopology F T.X
  let j : rationalPoints T → neutralPoints m.i := fun t => ⟨rationalPoints.map i t, t, rfl⟩
  have hj : Continuous j := (continuous_rationalPointMap F i.hom.hom).subtype_mk _
  have h1 : j 1 = 1 := Subtype.ext (map_one (rationalPoints.map i))
  have ho := (hj.tendsto 1).eventually (h1.symm ▸ h : ∀ᶠ a in 𝓝 (j 1), a.val ∈ rationalConjDomain z)
  let f := fun w : rationalPoints (geometricGroup G) =>
    (bc).map i ≫ ((geometricGroup G).innerIso w).hom
  have eval (w : rationalPoints (geometricGroup G)) (x : rationalPoints T) :
      rationalPoints.map (f w) (extK T x) = w * extK G (j x).val * w⁻¹ := by
    change _ = w * extK G (rationalPoints.map i x) * w⁻¹
    rw [GaloisPointComparison.rationalExtend_map]
    unfold f
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self]
    rfl
  rintro ⟨_, x, rfl⟩
  change ∃ r, up G r = z * up G (j x).val * z⁻¹
  suffices ∃ r, extK G r = z * extK G (j x).val * z⁻¹ by
    simpa only [rationalExtend_eq_baseChangeBasePoint] using this
  apply TorusTransporter.exists_rationalExtend_of_fixed F Kbar
  intro σ
  rw [map_mul, map_mul, map_inv, rationalConjugate_rationalExtend, ← eval, ← eval]
  apply extend_equality
  filter_upwards [ho] with t ht
  obtain ⟨r, hr⟩ := ht
  have he : extK G r = z * extK G (j t).val * z⁻¹ := by
    simpa only [rationalExtend_eq_baseChangeBasePoint] using hr
  rw [eval, eval, ← he, ← rationalConjugate_rationalExtend F Kbar G σ r, he,
    map_mul, map_mul, map_inv, rationalConjugate_rationalExtend]

end Langlands.Endoscopy.SimultaneousTransfer
