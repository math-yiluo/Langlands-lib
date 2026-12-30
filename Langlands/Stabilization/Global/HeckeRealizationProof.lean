import Langlands.Stabilization.Global.HeckeRealization

/-! # Spherical expansions and selected traces of the same radius forms -/

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

open Filter

namespace Langlands.Stabilization.Global
open HeckeOrigin HeckeRealization

universe v w

/-- Regroup the displayed traces by compatible family and identify the original
pair coefficients with the selected operators on each prescribed display. -/
theorem heckeRealization : HeckeRealizationStatement.{v,w} := by
  intro laws hu hl hg ho hf F _ _ X _ _ T K ram SpecIndex C M r e he S N d hinv hM D hb
  obtain ⟨I, hI, hQ⟩ := laws.displayed laws.bi laws.shell laws.convolution laws.types
    hu hl hg C e he S N d hM.1
  choose R hR Q hShell hFamily using fun t =>
    expands e N t (I t) D (fun V hV => hQ V (D V hV) t)
  have radius (V) (hV : X.V ⊆ V) (t : ℝ) :
      (levi C M r).AtRadius (joint C N (D V hV)) t (I t) :=
    at_radius e N (D V hV) t (I t) C M r hf (hb V hV) (hShell t V hV)
      (value e N (D V hV) t (I t) C M r ho he hinv hM (hShell t V hV))
  refine ⟨I, R, hI, hR, ?_, fun V hV t =>
    ⟨Q t V hV, hShell t V hV, hFamily t V hV, radius V hV t⟩⟩
  exact (eventually_ge_atTop X.V).frequently.mono fun V hV =>
    ⟨D V hV, fun t _ => radius V hV t⟩

end Langlands.Stabilization.Global
