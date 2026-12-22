import Langlands.Stabilization.Ordinary.Spectral.DiscreteCoverage
import Langlands.Stabilization.Ordinary.Spectral.LevelLimit

/-! # Simultaneous archimedean powers on the components of an ordinary discrete system -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [NumberField F]

theorem Enlarges.ambient_mono {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {A : CentralDatum F G} {L M : A.Level} (h : Enlarges L M) :
    ambientLevel L ≤ ambientLevel M := by
  intro f hf
  constructor
  · intro y hy
    simpa only [awayPart_mono F G L.V h.le] using h.project _ (hf.1 y hy)
  · intro k hk y
    obtain ⟨j, hj, he⟩ := h.embed k hk
    rw [← he]
    exact hf.2 j hj y

namespace DiscretePowers

open DiscreteCoverage
universe w
variable {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType

local instance componentAffineHom (C : Component F) : IsAffineHom C.G.X.hom :=
  C.reductive.isAffineHom

variable (D : DiscreteSystem.{w} G)

/-- A test-preserving archimedean operator for each connected component. -/
structure Operators where
  op : ∀ i : G.Index, (InfiniteAdelicGroupPoints F (G.component i).G → ℂ) →ₗ[ℂ]
    (InfiniteAdelicGroupPoints F (G.component i).G → ℂ)
  preserves : ∀ i, (D.component i).A.D.PreservesArch (op i)

variable {D} (L : D.Level)

abbrev Tuples := ∀ i, ambientLevel (L.test i)

theorem arch (i : G.Index) : ∀ v : NumberField.InfinitePlace F, Sum.inl v ∈ (L.test i).V := by
  rw [L.places]
  exact L.arch

/-- Project the untransformed tuple at the given level. -/
def input : Tuples L →ₗ[ℂ] L.Tests :=
  LinearMap.piMap fun i => atLevel (L.test i) (closed D i)

/-- Apply the operators on the ambient groups before restriction and projection. -/
def transform (P : Operators D) (n : ℕ) : Tuples L →ₗ[ℂ] L.Tests :=
  LinearMap.piMap fun i => levelPower (L.test i) (arch L i) (closed D i) (P.preserves i) n

@[simp] theorem transform_zero (P : Operators D) : transform L P 0 = input L := rfl

theorem adelic_transform (P : Operators D) (n : ℕ) (f : Tuples L) (i : G.Index) :
    ((L.test i).adelic (transform L P n f i)).val =
      (D.component i).A.project ((D.component i).A.D.toNormOne
        (((P.preserves i).action ^ n) (f i).val)) := by
  rw [← (L.test i).project_lift]
  exact project_levelPower (L.test i) (arch L i) (closed D i) (P.preserves i) n (f i)

variable {L} {M : D.Level}

def enlarge (h : Refines L M) : Tuples L →ₗ[ℂ] Tuples M :=
  LinearMap.piMap fun i => Submodule.inclusion (h.component i).ambient_mono

theorem transform_enlarge (h : Refines L M) (P : Operators D) (n : ℕ) (f : Tuples L) :
    transform M P n (enlarge h f) = h.enlarge (transform L P n f) := by
  funext i
  apply (M.test i).adelic_injective
  rw [h.adelic_enlarge]
  apply Subtype.ext
  rw [adelic_transform, adelic_transform]
  rfl

private theorem same_level {C : GroupScheme (Spec (CommRingCat.of F))} [IsAffine C.X.left]
    {A : CentralDatum F C} (N N' : A.Level) (U : OpenSubgroup (FiniteAdelicGroupPoints F C))
    (hV : N.V = N'.V) (hK : N.K = outsideLevel U N.V)
    (hK' : N'.K = outsideLevel U N'.V) : N = N' := by
  cases N
  cases N'
  cases hV
  cases hK.trans hK'.symm
  rfl

/-- Every given level test becomes the initial test of simultaneous power
sequences for arbitrary operators at every sufficiently large set of places. -/
theorem eventually_input (L : D.Level) (g : L.Tests) :
    ∀ᶠ V : Finset (Place F) in atTop, ∃ M : D.Level, M.V = V ∧
      ∃ h : Refines L M, ∃ f : Tuples M, input M f = h.enlarge g := by
  have : Finite G.Index := G.finite
  choose a ha using fun i => (D.component i).A.D.toNormOne_surjective ((L.test i).lift (g i))
  have he : ∀ᶠ V : Finset (Place F) in atTop, ∀ i : G.Index,
      ∃ N : (D.component i).A.Level, N.V = V ∧
        N.K = outsideLevel (SphericalLevel.finiteUnit (L.levels i)) N.V ∧
        (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ N.V) ∧ a i ∈ ambientLevel N :=
    eventually_all.mpr fun i => eventually_ambientLevel (SphericalLevel.compact_finiteUnit _)
      (split D i) (a i)
  filter_upwards [he, eventually_discreteLevel L (fun i => (L.test i).lift (g i))] with V hh hV
  obtain ⟨M, hv, h, _⟩ := hV
  have hm (i : G.Index) : a i ∈ ambientLevel (M.test i) := by
    obtain ⟨N, hn, hk, _, hf⟩ := hh i
    have heq := same_level N (M.test i) (SphericalLevel.finiteUnit (L.levels i))
      (by rw [hn, M.places, hv]) hk (by rw [← h.levels]; exact test_outside M i)
    exact heq ▸ hf
  refine ⟨M, hv, h, fun i => ⟨a i, hm i⟩, ?_⟩
  funext i
  apply (M.test i).adelic_injective
  rw [h.adelic_enlarge]
  apply Subtype.ext
  change ((M.test i).adelic (atLevel (M.test i) (closed D i) ⟨a i, hm i⟩)).val = _
  rw [adelic_atLevel]
  exact (congrArg (D.component i).A.project (ha i)).trans ((L.test i).project_lift (g i))

end DiscretePowers
end Langlands.Stabilization.Ordinary.Spectral
