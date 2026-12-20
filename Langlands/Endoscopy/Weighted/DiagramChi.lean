import Langlands.Endoscopy.Weighted.TameChi
import Langlands.Endoscopy.Weighted.DiagramRamifiedRoots
import Langlands.Endoscopy.Weighted.DiagramLieOrbit

/-! # Tame characters at the diagram root representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois.Separable Geometry.Building

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

namespace DiagramRootChart
open RootCharacter
variable {R : DiagramRootChart C K S} {i : R.Index}

theorem Symmetric.reverses (h : R.Symmetric i) : R.Reverses i h.choose⁻¹ := by
  simpa only [Reverses, inv_inv] using h.choose_spec

/-- The sign automorphism on a symmetric root field. -/
def Symmetric.signAut (h : R.Symmetric i) : R.rootField i ≃+* R.rootField i :=
  h.reverses.involution.toRingEquiv

theorem Symmetric.involutive (h : R.Symmetric i) : Function.Involutive h.signAut :=
  fun x => Subtype.ext (h.reverses.square x)

theorem Symmetric.signAut_apply (h : R.Symmetric i) {σ : K ≃ₐ[F] K} (hr : R.Reverses i σ)
    (x : R.rootField i) : h.signAut x = hr.involution x := by
  change h.reverses.involution x = _
  rw [h.reverses.involution_eq hr]

/-- The norm characters of the fixed fields at the symmetric representatives. -/
structure NormCharacters (R : DiagramRootChart C K S) where
  character : ∀ i (h : R.Symmetric i), fixedUnits h.signAut →* ℂˣ
  continuous : ∀ i h, Continuous (character i h)
  kernel : ∀ i h x, character i h x = 1 ↔ x ∈ (relativeNorm h.signAut h.involutive).range

namespace NormCharacters
variable (N : NormCharacters R)

/-- A choice at one representative. At symmetric roots this includes the exact test
for triviality on units, so that extension creates no new ramification. -/
structure Extension (i : R.Index) where
  χ : (R.rootField i)ˣ →* ℂˣ
  continuous : Continuous χ
  tame : TameRootCharacter (atZero χ)
  asymmetric : ¬R.Symmetric i → χ = 1
  restrict : ∀ (h : R.Symmetric i) (x : fixedUnits h.signAut), χ x = N.character i h x
  units : ∀ h : R.Symmetric i, (∀ u : R.rootField i, ‖u‖ = 1 → atZero χ u = 1) ↔
    ∀ x : fixedUnits h.signAut, ‖(x.val : R.rootField i)‖ = 1 → N.character i h x = 1
  inverse : ∀ (h : R.Symmetric i) z, atZero χ (h.signAut z) = (atZero χ z)⁻¹

section
variable [IsUltrametricDist K] {p : ℕ} [Fact p.Prime]

def extend (hp : ‖(p : K)‖ < 1) (ho : 2 < p) (i : R.Index) : N.Extension i := by
  classical
  by_cases h : R.Symmetric i
  · letI : IsUltrametricDist (R.rootField i) := IsUltrametricDist.subtype _
    have hp' : ‖(p : R.rootField i)‖ < 1 := by
      have he : ‖(p : R.rootField i)‖ = ‖(p : K)‖ :=
        congrArg norm (map_natCast (R.rootField i).val _)
      exact he.trans_lt hp
    have hex := exists_tame_of_norm h.signAut h.involutive hp' ho (N.character i h)
      (N.continuous i h) (fun x => (N.kernel i h _).mpr ⟨x, rfl⟩)
    have hs := hex.choose_spec
    exact ⟨hex.choose, hs.1, hs.2.1, fun hn => (hn h).elim, fun _ => hs.2.2.1,
      fun _ => hs.2.2.2.1, fun _ => hs.2.2.2.2⟩
  · refine ⟨1, continuous_const, ?_, fun _ => rfl, fun hh => (h hh).elim,
      fun hh => (h hh).elim, fun hh => (h hh).elim⟩
    intro z hz
    have hn : z ≠ 0 := by
      intro he
      simp [he] at hz
    exact (atZero_apply 1 (Units.mk0 z hn)).trans rfl

end

variable (e : ∀ i, N.Extension i) (s : D.Y →+ Additive ℂˣ)
  (a b : ∀ i, (R.rootField i)ˣ)

def roots : DiagramTransferRoots R := ⟨s, a, fun i => atZero (e i).χ, b⟩

theorem tame (i : R.Index) : TameRootCharacter ((N.roots e s a b).χ i) := (e i).tame

theorem asymmetric (i : R.Index) (h : ¬R.Symmetric i) (z : R.rootField i) (hz : z ≠ 0) :
    (N.roots e s a b).χ i z = 1 := by
  change atZero (e i).χ (Units.mk0 z hz) = 1
  rw [atZero_apply, (e i).asymmetric h]
  rfl

theorem mem_ramified_iff (i : R.Index) :
    i ∈ ramifiedRootIndices (N.roots e s a b).factor ↔
      ∃ (h : R.Symmetric i) (x : fixedUnits h.signAut), ‖(x.val : R.rootField i)‖ = 1 ∧
        x ∉ (relativeNorm h.signAut h.involutive).range := by
  classical
  rw [ramifiedRootIndices, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  constructor
  · intro hn
    have h : R.Symmetric i := by
      by_contra ha
      exact hn (fun z hz => N.asymmetric e s a b i ha z (by intro he; simp [he] at hz))
    refine ⟨h, ?_⟩
    by_contra! hu
    exact hn (((e i).units h).mpr fun x hx => (N.kernel i h x).mpr (hu x hx))
  · rintro ⟨h, x, hx, hn⟩ hu
    exact hn ((N.kernel i h x).mp (((e i).units h).mp hu x hx))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]

theorem inertia_of_mem_ramified
    (hn : ∀ i (h : R.Symmetric i), ¬R.InertiaSymmetric i → ∀ x : fixedUnits h.signAut,
      ‖(x.val : R.rootField i)‖ = 1 → x ∈ (relativeNorm h.signAut h.involutive).range)
    (i : R.Index) (hi : i ∈ ramifiedRootIndices (N.roots e s a b).factor) :
    R.InertiaSymmetric i := by
  obtain ⟨h, x, hx, hnx⟩ := (N.mem_ramified_iff e s a b i).mp hi
  exact Classical.byContradiction fun hu => hnx (hn i h hu x hx)

theorem ramifiedData [CharZero K] (ε : rationalPoints S.toGrp)
    (hn : ∀ i (h : R.Symmetric i), ¬R.InertiaSymmetric i → ∀ x : fixedUnits h.signAut,
      ‖(x.val : R.rootField i)‖ = 1 → x ∈ (relativeNorm h.signAut h.involutive).range)
    (ha : ∀ i (h : R.Symmetric i), h.signAut (a i) = -(a i : R.rootField i))
    (hb : ∀ i (h : R.Symmetric i), ((N.roots e s a b).factor i).active (R.value ε i) →
      h.signAut (b i) = -(b i : R.rootField i)) : (N.roots e s a b).RamifiedData ε := by
  intro i hi
  obtain ⟨h, _⟩ := (N.mem_ramified_iff e s a b i).mp hi
  refine ⟨N.inertia_of_mem_ramified e s a b hn i hi, fun σ hr => ?_⟩
  simp only [← h.signAut_apply hr]
  exact ⟨ha i h, hb i h, (e i).inverse h⟩

end NormCharacters
end DiagramRootChart
end Langlands.Endoscopy.Weighted
