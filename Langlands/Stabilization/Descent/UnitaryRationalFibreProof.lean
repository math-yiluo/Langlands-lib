import Langlands.Stabilization.Descent.UnitaryCentralizerProof
import Langlands.Stabilization.TwistedElliptic.EllipticClassesProof
import Mathlib.Algebra.Module.PUnit

/-! # The rational fibre of the unitary identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.TwistedConjugacy
open TwistedElliptic TwistedElliptic.Centralizer TwistedElliptic.EllipticClasses
open UnitaryOrbit

namespace UnitaryOrbit

/-- A trivial geometric component group forces the fibre to consist of the base class. -/
private theorem trivial_components (hc : DescentComponentsStatement)
    {Γ I G : Type} [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
    [MulDistribMulAction Γ I] [MulDistribMulAction Γ G]
    {D : DescentInclusion Γ I G} (B : DescentComponents D) [Subsingleton B.Q] :
    Nat.card (fixedGroup Γ B.Q) = 1 ∧ Nat.card B.rational.range = 1 ∧
    B.rationalIndex = 1 ∧ Nat.card B.fibre = 1 ∧ B.fibre = {D.doubleClass D.base} := by
  obtain ⟨-, -, -, hi, hf⟩ := hc D B
  have hq : Nat.card (fixedGroup Γ B.Q) = 1 := Nat.card_unique
  have hr : Nat.card B.rational.range = 1 := Nat.card_unique
  have hind := hi.symm.trans hr
  rw [hind, mul_one, hq] at hf
  refine ⟨hq, hr, hind, hf, Set.eq_singleton_iff_unique_mem.mpr ?_⟩
  have hb : D.doubleClass D.base ∈ B.fibre := by
    refine ⟨1, ⟨1, ?_, 1, (fixedGroup Γ G).one_mem, ?_⟩, rfl⟩
    · rw [map_one]
      exact D.base.property
    · rw [map_one, mul_one]
  have hs := (Nat.card_eq_one_iff_unique.mp hf).1
  exact ⟨hb, fun x hx => congrArg Subtype.val (hs.elim ⟨x, hx⟩ ⟨_, hb⟩)⟩

/-- Right translation by a rational point accounts for the right factor in the double class. -/
theorem Chart.returns_iff_doubleClass (C : Chart) (D : C.Inclusion)
    (he : D.j.range = geomFull C.hG C.θ 1) (y : D.Y) :
    C.returns y.val ↔ D.doubleClass y = D.doubleClass D.base := by
  have : IsAffineHom C.G.X.hom := C.hG.isAffineHom
  rw [eq_comm, DescentInclusion.doubleClass, DescentInclusion.doubleClass, DoubleCoset.eq]
  change C.returns y.val ↔ ∃ z ∈ D.j.range, ∃ g ∈ fixedGroup (Gal ℚ) (Geom C.G),
    y.val = z * 1 * g
  rw [he]
  constructor
  · rintro ⟨r, hr⟩
    let g := geometricPoint r
    refine ⟨y.val * g⁻¹, (mem_full_iff C.hG).mpr ?_, g, fixed_geo r, ?_⟩
    · rw [endpoint_mul C.θ hr, ← endpoint_mul C.θ (geo_conj C.θ r 1).symm]
      simp [g, endpoint]
    · rw [mul_one, inv_mul_cancel_right]
  · rintro ⟨z, hz, g, hg, hy⟩
    obtain ⟨r, rfl⟩ := descend (x := g) hg
    exact ⟨r, by rw [hy, mul_one, endpoint_mul C.θ ((mem_full_iff C.hG).mp hz), geo_conj]⟩

end UnitaryOrbit

/-- The rational identity has exactly one returning double class. -/
theorem unitaryRationalFibre : UnitaryRationalFibreStatement := by
  intro hc C
  have : IsAffineHom C.G.X.hom := C.hG.isAffineHom
  have : IsAffine C.G.X.left := isAffine_of_isAffineHom C.G.X.hom
  have : Smooth C.G.X.hom := C.hG.smooth
  let D : C.Inclusion := {
    j := GaloisH1.onPoints (stableι C.hG C.θ 1)
    inj := EllipticTransport.closed_inj _ (stableCentralizer C.hG C.θ 1).1
    equivariant := GaloisH1.onPoints_smul _
    lc := GaloisPoint.conjugate_isLocallyConstant ℚ K C.G }
  have he : D.j.range = geomFull C.hG C.θ 1 := C.geomStable_eq_full
  have hret := C.returns_iff_doubleClass D he
  refine ⟨D, rfl, fun _ => Iff.rfl, hret, ?_⟩
  let B : DescentComponents D := {
    Z := Geom C.Z.group
    i := GaloisH1.onPoints C.Z.hom
    inj := EllipticTransport.closed_inj _ C.Z.closed
    equivariant := GaloisH1.onPoints_smul _
    contains := he.le
    Q := PUnit.{1}
    π := 1
    onto := fun _ => ⟨1, Subsingleton.elim _ _⟩
    kernel := by
      rw [he]
      ext z
      exact iff_of_true rfl ⟨z, rfl⟩
    compatible := fun _ _ => Subsingleton.elim _ _ }
  have : Subsingleton B.Q := inferInstanceAs (Subsingleton PUnit.{1})
  obtain ⟨hq, hr, hi, hf, hs⟩ := trivial_components hc B
  refine ⟨B, rfl, hq, hr, hi, hf, hs, ?_⟩
  rintro R hinj ⟨y, hy, ey⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨⟨y, hy⟩, (hret y).mpr ey⟩, ?_⟩
  rintro ⟨⟨z, hz⟩, hretz⟩
  exact Subtype.ext (Subtype.ext (hinj hz hy (((hret z).mp hretz).trans ey.symm)))

end Langlands.Stabilization.Descent
