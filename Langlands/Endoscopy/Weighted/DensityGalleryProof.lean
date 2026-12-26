import Langlands.Endoscopy.Weighted.DensityGallery
import Langlands.Endoscopy.Weighted.DensityMassProof
import Langlands.Endoscopy.Weighted.DensityPieceProof
import Langlands.Endoscopy.Weighted.ExtremalCoordinatesProof
import Langlands.Endoscopy.Weighted.GalleryMassProof
import Langlands.Endoscopy.Weighted.PolynomialMassProof
import Langlands.Endoscopy.Weighted.TriangularWallsProof

/-! # Adjacent height ratios for a unipotent chart: proof -/

open Classical Filter Topology MeasureTheory
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open TorusCancellation

universe t m e u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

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

/-- The triangular equations give the denominators. The gallery product on the
reference marginal gives positive mass there, which the density transfers to the
Haar chart. The mass gives the bounds, and the presentation gives the piece. -/
theorem densityGallery_of (htri : TriangularOutputStatement.{t})
    (hgal : GalleryMassStatement.{u,v,w,z,t,max w u,t}) (hmass : OrbitMassStatement.{t,m,e})
    (hpos : DensityPositiveStatement.{t,m,max w u,t})
    (hpres : DensityPresentationStatement.{t,m,e,u,v}) :
    DensityGalleryStatement.{t,m,e,u,v,w,z} := by
  intro I _ F _ _ _ _ _ S hdense R A D Q E _ _ _ Φ a hΦ ha L V p hout
    G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C H J δ U Z hZ
  let := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hden : V.Denominators p := fun ω =>
    htri F I A.idx V.κ (positions F S) D (fun k b x => p ω b x k) (hout ω)
  have hm : V.Mass p := by
    intro ω
    obtain ⟨hmeas, g, T, N, r, d, hg, hmatch, hν, hj, hstep, horder, hterm⟩ := hZ ω
    let χ (i : Fin T.length) (b : Torus F I) : F := eval (V.ψ (r i)) b
    let c (b : Torus F I) : ℝ := ∏ i, ‖χ i b - (χ i b)⁻¹‖ ^ d i
    have hgp := hgal U T N F χ d hstep hν hj _ U.D.marginal id (MeasurePreserving.id _) Z.L
      Z.measurable Z.positive Z.finite g hg hterm
    have heq : (fun b x => ‖V.factor ω b • p ω b x‖) = fun b x => c b * ‖p ω b x‖ := by
      funext b x
      rw [norm_smul, V.norm_factor_eq]
      exact congrArg (· * ‖p ω b x‖) (prod_by_direction r d (V.order ω) horder
        (fun j => ‖(eval (V.ψ j) b : F) - (eval (V.ψ j) b : F)⁻¹‖)).symm
    change PositiveMass (𝓝[positions F S] 1) A.dz A.W (fun b x => ‖V.factor ω b • p ω b x‖)
    rw [heq]
    refine hpos Z (𝓝[positions F S] 1) (fun b y => c b * g b y) (fun b x => c b * ‖p ω b x‖)
      (fun b => (hg b).const_mul _) (fun b => (hmeas b).const_mul _) ?_ hgp
    filter_upwards [hmatch] with b hb
    filter_upwards [hb] with q hq hL y hy
    rw [hq hL y hy]
  have hb : V.Bounds p := hmass F I S hdense R D (Q.chart D) E Φ a L V p hden hm
  exact ⟨hden, hm, hb, fun W hW => hpres W hΦ ha V p hW hden hb⟩

/-- Adjacent height ratios for a unipotent chart give the denominators, the mass,
the bounds and a piece of every compatible moving orbit. -/
theorem densityGallery : DensityGalleryStatement.{t,m,e,u,v,w,z} :=
  densityGallery_of triangularOutput galleryMass orbitMass
    (densityPositive densityComparison) densityPresentation

end Langlands.Endoscopy.Weighted.Unramified
