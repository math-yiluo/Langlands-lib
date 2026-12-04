import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicGroupPolish
import Langlands.Representation.Unitary.CompactIsometricAverage

/-! # Density of archimedean finite vectors at a fixed compact open level -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj

set_option quotPrecheck false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Analysis AdelicGroupPoints RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "R" => canonicalL2BoundedRightAction hG
local notation "π" => canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG

/-- In the fixed vectors of a compact open finite level of a closed invariant
subspace, the archimedean finite vectors of that same level are dense. -/
theorem mem_closure_canonicalFiniteVectors_atLevel
    (K : Subgroup A) (hK : IsCompact (K : Set A)) (L : Subgroup Af)
    (hL : IsOpen (L : Set Af)) (hLc : IsCompact (L : Set Af)) (V : Submodule ℂ H)
    (hV : IsClosed (V : Set H)) (hVa : ∀ g : A, ∀ v ∈ V, π g v ∈ V)
    (w : H) (hw : w ∈ V) (hwL : ∀ l ∈ L, π (ofFinite F G l) w = w) :
    w ∈ closure {v | v ∈ V ∧ IsCanonicalL2FiniteVector hG K v ∧
      ∀ l ∈ L, π (ofFinite F G l) v = v} := by
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hLc
  letI : SecondCountableTopology L :=
    TopologicalSpace.Subtype.secondCountableTopology (L : Set Af)
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  let σ := (R).comp ((ofFinite F G).toMonoidHom.comp L.subtype)
  have hnorm (l : L) (v : H) : ‖σ l v‖ = ‖v‖ :=
    norm_canonicalL2RightAction hG (ofFinite F G l) v
  have hcont (v : H) : Continuous (fun l : L => σ l v) :=
    (continuous_canonicalL2RightAction_orbit hG v).comp
      ((ofFinite F G).continuous.comp continuous_subtype_val)
  let P := compactIsometricAverage L σ hnorm hcont
  have hPw : P w = w := compactIsometricAverage_eq_self L σ hnorm hcont w
    (fun l => hwL l l.property)
  have hPfix (v : H) (l : Af) (hl : l ∈ L) : π (ofFinite F G l) (P v) = P v :=
    compactIsometricAverage_fixed L σ hnorm hcont ⟨l, hl⟩ v
  have hPV (v : H) (hv : v ∈ V) : P v ∈ V := by
    change compactIsometricAverage L σ hnorm hcont v ∈ V
    rw [compactIsometricAverage_apply]
    exact (V.restrictScalars ℝ).convex.integral_mem hV
      (Filter.Eventually.of_forall (fun l : L => hVa (ofFinite F G l) v hv))
      (compactIsometricOrbit_integrable L σ hnorm hcont v)
  have hcomm (g : InfiniteAdelicGroupPoints F G) (v : H) :
      R (ofInfinite F G g) (P v) = P (R (ofInfinite F G g) v) := by
    refine compactIsometricAverage_intertwiner L σ hnorm hcont σ hnorm hcont
      (R (ofInfinite F G g)) (fun l u => ?_) v
    change R (ofInfinite F G g) (R (ofFinite F G (l : Af)) u) =
      R (ofFinite F G (l : Af)) (R (ofInfinite F G g) u)
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, (factors_commute F G g (l : Af)).eq,
      map_mul, ContinuousLinearMap.mul_apply]
  let C := K.comap (ofInfinite F G).toMonoidHom
  let O (v : H) := Submodule.span ℂ (Set.range fun k : C => π (ofInfinite F G k.val) v)
  have hPfin (v : H) (hv : IsCanonicalL2FiniteVector hG K v) :
      IsCanonicalL2FiniteVector hG K (P v) := by
    letI : FiniteDimensional ℂ (O v) := hv.1
    refine ⟨?_, L, hL, hPfix v⟩
    change FiniteDimensional ℂ (O (P v))
    have he : O (P v) = (O v).map P.toLinearMap := by
      simp only [O, Submodule.map_span, ← Set.range_comp]
      exact congrArg (Submodule.span ℂ) (congrArg Set.range (funext fun k : C => hcomm k v))
    rw [he]
    exact Module.Finite.map _ _
  have h := mem_closure_finiteVector_of_fixed hG hK hV hVa hw hL hwL
  rw [← hPw]
  refine closure_mono ?_ (mem_closure_image (P.continuous.continuousAt (x := w)) h)
  rintro _ ⟨v, ⟨hv, hvfin⟩, rfl⟩
  exact ⟨hPV v hv, hPfin v hvfin, hPfix v⟩

end Langlands.Global
