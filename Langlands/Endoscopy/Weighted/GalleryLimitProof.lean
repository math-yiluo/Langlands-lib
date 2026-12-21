import Langlands.Endoscopy.Weighted.GalleryLimit
import Langlands.Endoscopy.Weighted.ExtremalHeightsProof
import Langlands.Endoscopy.Weighted.GalleryMassProof
import Langlands.Endoscopy.Weighted.PolynomialMassProof
import Langlands.Endoscopy.Weighted.TriangularWallsProof

/-! # The weighted limit from triangular equations and height galleries -/

open Classical Filter Topology MeasureTheory
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open TorusCancellation

universe t m e u v w z

/-- Repeated steps in one direction give the sum of their exponents. -/
private theorem prod_by_direction {ι B : Type} [Fintype ι] [Fintype B]
    (r : ι → B) (d : ι → ℕ) (order : B → ℕ)
    (h : ∀ j, (∑ i with r i = j, d i) = order j) (x : B → ℝ) :
    (∏ i, x (r i) ^ d i) = ∏ j, x j ^ order j := by
  rw [← Finset.prod_fiberwise Finset.univ r (fun i => x (r i) ^ d i)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← h j, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- The triangular equations control the denominators, and the height ratios
control the norms after multiplication by the correction factors. -/
theorem galleryLimit_of (htri : TriangularOutputStatement.{t})
    (hgal : GalleryMassStatement.{u,v,w,z,t,t,t}) (hmass : OrbitMassStatement.{t,m,e}) :
    GalleryLimitStatement.{t,m,e,u,v,w,z} := by
  intro F _ _ _ _ _ I _ S hsep R D C hK E _ _ _ Φ a hΦ ha A V w hrea hout
    G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B P J H σ U f hf hgs
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hden : V.Denominators w := fun ω =>
    htri F I C.L.ι V.κ (positions F S) D (fun k b x => w ω b x k) (hout ω)
  refine extremalLimit F I S hsep R D C (nonempty_of_measure_ne_zero hK.ne') E Φ a hΦ ha
    A V w hrea hden ?_
  refine hmass F I S (dense_positions hsep) R D C E Φ a A V w hden ?_
  intro ω
  obtain ⟨hmeas, L, Q, r, d, hν, hj, hstep, horder, hterm⟩ := hgs ω
  let χ (i : Fin L.length) (b : Torus F I) : F := eval (V.ψ (r i)) b
  have hpos := hgal U L Q F χ d hstep hν hj (C.L.ι → F) C.L.μ f hf C.L.K
    C.L.compact.isClosed.measurableSet hK C.L.compact.measure_lt_top.ne
    (fun b x => ‖w ω b x‖) hmeas hterm
  have heq : (fun b x => ‖V.factor ω b • w ω b x‖) =
      fun b x => (∏ i, ‖χ i b - (χ i b)⁻¹‖ ^ d i) * ‖w ω b x‖ := by
    funext b x
    rw [norm_smul, V.norm_factor_eq]
    exact congrArg (· * ‖w ω b x‖) (prod_by_direction r d (V.order ω) horder
      (fun j => ‖(eval (V.ψ j) b : F) - (eval (V.ψ j) b : F)⁻¹‖)).symm
  rw [heq]
  exact hpos

/-- The weighted limit on an orbit chart with triangular equations and height galleries. -/
theorem galleryLimit : GalleryLimitStatement.{t,m,e,u,v,w,z} :=
  galleryLimit_of triangularWalls.2 galleryMass orbitMass

end Langlands.Endoscopy.Weighted.Unramified
