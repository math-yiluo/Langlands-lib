import Langlands.Endoscopy.Weighted.FacetIwahoriLinear
import Langlands.Endoscopy.Weighted.FacetIwahoriTranslation
import Langlands.Endoscopy.Weighted.FacetChartHeightImageProof
import Langlands.Endoscopy.Weighted.FacetAnisotropicChartBounds
import Langlands.Endoscopy.Weighted.FacetSubsystemBoundsProof

/-! # Realization of the common Iwahori–Weyl group on the chart apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

namespace Chart

variable {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ} {N : ℕ}

/-- The rational normalizer of the maximal split torus in the chart torus.
Specialness supplies such a torus. The carrier is independent of its presentation. -/
def splitNormalizer (C : Chart R P) (h : C.Special v₀) : Subgroup (rationalPoints C.G) where
  carrier := {g | C.NormalizesSplitTorus g}
  one_mem' := by
    obtain ⟨_, _, _, ha, hs, -⟩ := h
    exact (normalizesSplitTorus_iff ha hs).mpr (Subgroup.one_mem _)
  mul_mem' := by
    obtain ⟨_, _, _, ha, hs, -⟩ := h
    intro g l hg hl
    exact (normalizesSplitTorus_iff ha hs).mpr
      (Subgroup.mul_mem _ ((normalizesSplitTorus_iff ha hs).mp hg)
        ((normalizesSplitTorus_iff ha hs).mp hl))
  inv_mem' := by
    obtain ⟨_, _, _, ha, hs, -⟩ := h
    intro g hg
    exact (normalizesSplitTorus_iff ha hs).mpr
      (Subgroup.inv_mem _ ((normalizesSplitTorus_iff ha hs).mp hg))

theorem mem_splitNormalizer (h : C.Special v₀) (g : rationalPoints C.G) :
    g ∈ C.splitNormalizer h ↔ C.NormalizesSplitTorus g := Iff.rfl

variable (hA : AnisotropicChartBoundsStatement.{i,x,y,r,u})
  (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
  (hW : C.NormalizedBy W) (ht : C.Realizes t) (h₀ : t.Position v₀) (h : C.Special v₀)

include hA hp hr hW ht h₀ h in
/-- Split the comparison into the action of the special fixer and the translation action
of the minimal Levi. No choice of an inherited Levi or invariant metric is needed. -/
theorem lifts_of_anisotropicChartBounds :
    (∀ n : t.iwahoriWeyl v₀, ∃ g, C.NormalizesSplitTorus g ∧ C.Lifts t n g) ∧
    (∀ g, C.NormalizesSplitTorus g → ∃! n : t.iwahoriWeyl v₀, C.Lifts t n g) := by
  obtain ⟨T, _, a, ha, hs, hnorm⟩ := h
  obtain ⟨hlin, hfix⟩ := Chart.linearWeyl_factors ha hs ht h₀ hnorm
  obtain ⟨M, j, hj, -, hmax, hZ⟩ := ht.exists_minimalChart ha hs
  obtain ⟨s, hts, hM⟩ := subsystemTransportStatement ht hj
  have hmin := hts.minimalRoots_eq
  obtain ⟨htr, hcent⟩ := hj.translation_lifts subsystemBounds hp hr hW ht hts (by
    intro l hl hz
    simpa only [Transport.translations, Set.mem_ofPred_eq, hl, true_and, Transport.leviRelations,
      hmin] using chartHeightImage hM l hl hz) (hA hp hr (hW.restrict hj) hM hmax hmin)
  refine Chart.lifts_of_factors hnorm ha hs ht h₀ hlin hfix ?_ ?_
  · intro l hl
    obtain ⟨m, -, hm⟩ := htr l hl
    exact ⟨rationalPoints.map j m, hZ ▸ (show rationalPoints.map j m ∈
      (rationalPoints.map j).range from ⟨m, rfl⟩), hm⟩
  · intro z hz
    rw [← hZ] at hz
    obtain ⟨m, rfl⟩ := hz
    obtain ⟨l, hl, -, hm⟩ := hcent m
    exact ⟨l, hl, hm⟩

/-- Send a rational normalizer element to the unique common motion it lifts. -/
def normalizerToIwahoriWeyl : C.splitNormalizer h →* t.iwahoriWeyl v₀ :=
  let ex := fun g : C.splitNormalizer h =>
    ((lifts_of_anisotropicChartBounds hA hp hr hW ht h₀ h).2 g g.property).exists
  { toFun := fun g => (ex g).choose
    map_one' := Lifts.unique (n := (ex 1).choose) (m := 1) (ex 1).choose_spec
      (fun v _ => carries_self_iff.mpr (C.fixer v).one_mem) ht h₀
    map_mul' := fun g l =>
      Lifts.unique (n := (ex (g * l)).choose) (m := (ex g).choose * (ex l).choose)
        (ex (g * l)).choose_spec (Lifts.mul (n := (ex g).choose) (m := (ex l).choose)
          (ex g).choose_spec (ex l).choose_spec) ht h₀ }

theorem normalizerToIwahoriWeyl_eq_iff (g : C.splitNormalizer h) (n : t.iwahoriWeyl v₀) :
    normalizerToIwahoriWeyl hA hp hr hW ht h₀ h g = n ↔ C.Lifts t n g := by
  have hg : C.Lifts t (normalizerToIwahoriWeyl hA hp hr hW ht h₀ h g) g :=
    ((lifts_of_anisotropicChartBounds hA hp hr hW ht h₀ h).2 g g.property).exists.choose_spec
  exact ⟨fun he => he ▸ hg, fun hn => Lifts.unique (m := n) hg hn ht h₀⟩

theorem normalizerToIwahoriWeyl_surjective :
    Function.Surjective (normalizerToIwahoriWeyl hA hp hr hW ht h₀ h) := by
  intro n
  obtain ⟨g, hg, hn⟩ := (lifts_of_anisotropicChartBounds hA hp hr hW ht h₀ h).1 n
  exact ⟨⟨g, hg⟩, (normalizerToIwahoriWeyl_eq_iff hA hp hr hW ht h₀ h _ n).mpr hn⟩

theorem mem_ker_normalizerToIwahoriWeyl (g : C.splitNormalizer h) :
    g ∈ (normalizerToIwahoriWeyl hA hp hr hW ht h₀ h).ker ↔
      ∀ v, t.Position v → C.Fixes v g := by
  rw [MonoidHom.mem_ker, normalizerToIwahoriWeyl_eq_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => carries_self_iff

end Chart

/-- Apply the chart comparison at the special position of the inherited data. -/
theorem iwahoriWeylLift_of_anisotropicChartBounds
    (hA : AnisotropicChartBoundsStatement.{i,x,y,r,u}) :
    IwahoriWeylLiftStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ N hp hr _ h₀ Y
  exact Chart.lifts_of_anisotropicChartBounds hA hp hr Y.words Y.realizes h₀ Y.base.special

end Langlands.Endoscopy.Weighted.Facet
