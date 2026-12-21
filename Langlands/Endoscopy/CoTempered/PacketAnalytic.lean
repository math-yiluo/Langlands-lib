import Langlands.Endoscopy.CoTempered.PacketCompact
import Langlands.Endoscopy.CoTempered.PacketProducts
import Langlands.Endoscopy.CoTempered.ChamberSections
import Langlands.Endoscopy.CoTempered.MarkedMixed

/-! # The mixed family on the maximal packet induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries.PacketCompact
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open GenericIntertwining PairedExtension Mixed MeasureTheory Filter _root_.Topology
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u g r i o t v k a j w m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 100000
variable {V : Type t} [Group V] [TopologicalSpace V]
  {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
  {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
  {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
  {T : StarKeyData X (L.table G.extension) p}
  {Y : Index (Quadratic V)} {ψ₁ : Y.Param}
  {A : SortedModel X} {Q : Parabolic X.G} {C : A.Refined Q}
  (Z : PacketCompact.{u,g,r,i,o,t,v,k,a,j} L T Y ψ₁ C)

/-- Weyl systems for the six arrows, compact coefficients of the maximal
map and the two individual flat integral formulas near a chamber point. -/
structure AnalyticData (W : Type w) [Group W] where
  matrix : Z.upper.MatrixFactors Z.e
  exceptional : Mixed.Parameters X.factors.b Z.n → ℂ
  entire : AnalyticOnNhd ℂ exceptional Set.univ
  nonzero : ∃ z, exceptional z ≠ 0
  weyl : matrix.Imaginary W exceptional
  clear : Z.images.I.ClearedValues (Z.images.I.translate Z.images.w) Z.F
  regular : Z.images.I.RegularMap (Z.images.I.translate Z.images.w) Z.F
  P : Subgroup X.G
  M : Subgroup X.G
  N : Subgroup X.G
  outer : OuterParabolic P M N
  R : Reflection outer
  lift : Z.M.w.rep = R.w
  levi : Z.upper.P₀.D.M = R.fine.M
  closed : IsClosed (R.fine.M : Set X.G)
  [meas : MeasurableSpace N]
  [borel : BorelSpace N]
  [meas₁ : MeasurableSpace R.maximalDomain]
  [borel₁ : BorelSpace R.maximalDomain]
  [meas₀ : MeasurableSpace R.refinedDomain]
  [borel₀ : BorelSpace R.refinedDomain]
  μN : Measure N
  [haar : μN.IsHaarMeasure]
  μ : SelfDualMeasure X.factors.F (baseExtension X.factors.F) X.factors.ψF
  d : ℕ
  τ : LRep nonarchimedean (weilSubgroup X.factors.F (baseExtension X.factors.F)) d
  inv : X.G → InversionFields X.factors.ψF
  point : ℂ
  integrals : ∀ᶠ s in 𝓝 point,
    let α := X.factors.maximalMultiplier μ τ (inv R.w) s
    let β := X.factors.refinedMultiplier μ τ (inv R.w) s
    α ≠ 0 → β ≠ 0 → ∃ D : ChamberCoordinates.{g,max g r,m,n} Z.images.diagram R s,
      D.FlatIntegrals μN (Z.images.bottom s) α β

variable {Z} {W : Type w} [Group W]

theorem AnalyticData.mixedFamily (H : AnalyticData.{u,g,r,i,o,t,v,k,a,j,w,m,n} Z W)
    (inj : Function.Injective (Z.F 0)) :
    MixedFamily.{u,g,max g r,m,n} Z.images.diagram Z.M.w.rep X.factors := by
  refine ⟨Z.n, Z.e, Z.upper, H.matrix.presentation, Z.images, H.exceptional,
    rfl, H.entire, H.nonzero, H.matrix.products H.weyl, H.P, H.M, H.N, H.outer, H.R,
    H.meas, H.borel, H.meas₁, H.borel₁, H.meas₀, H.borel₀,
    H.μN, H.haar, H.μ, H.d, H.τ, H.inv, Z.representative, H.lift, H.levi, H.closed,
    H.clear, H.regular, inj, ?_⟩
  let := H.meas
  let := H.borel
  let := H.meas₁
  let := H.borel₁
  let := H.meas₀
  let := H.borel₀
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp H.integrals
  refine ⟨U, ho, ⟨H.point, hp⟩, ?_⟩
  intro s hs ha hd
  obtain ⟨D, hd'⟩ := hU hs ha hd
  exact ⟨D, (D.realizes_iff_flat _ _ _ _ ha hd).mpr hd'⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries.PacketCompact
