import Langlands.Endoscopy.Weighted.CommonExponentialOrbit

/-! # The exponential expansion for the selected representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
open GeometricLie StableOrbit LeviCoverIndexProof

namespace Refined
variable {D₀} (J : D₀.Refined) (i : D₀.Twists)

/-- Pull the smallness condition on a row back to the shifted base point. -/
theorem initial_domain : J.initial i ∈ B₀.parameter.E.domain := by
  obtain ⟨x, _⟩ := (J.refinement i).reps.covers _ J.toShift.shifted.base_mem
  obtain ⟨g, _, hg⟩ := J.conjugate i x
  let a : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F)) :=
    g.val ≫ (J.toShift.shifted.D.f ≫ J.schemeInclusion i).hom.hom
  have ha := B₀.parameter.E.stable a⁻¹ _ (D₀.integral.row i x).domain
  change a⁻¹ • D₀.integral.x i x ∈ B₀.parameter.E.domain at ha
  change D₀.integral.x i x = a • J.initial i at hg
  rwa [hg, inv_smul_smul] at ha

/-- The small exponential of the initial vector is rational. -/
def initialPoint : {a : rationalPoints D.G // pointExtend F (SeparableClosure F) D.G a =
    B₀.parameter.E.exp (J.initial i)} := by
  letI : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  apply Classical.indefiniteDescription
  apply exists_pointExtend_eq
  intro σ
  change σ • B₀.parameter.E.exp (J.initial i) = _
  rw [B₀.parameter.E.galois σ _ (J.initial_domain i)]
  exact congrArg B₀.parameter.E.exp ((extend (SeparableClosure F) D.G
    (Lie.targetMapLinear (J.schemeInclusion i) F J.toShift.shifted.basePoint)).property σ)

/-- The covering group in geometric coordinates, mapped into the ambient Levi. -/
abbrev fromCover := D₀.upper.group.affinePointsTarget
  (J.toShift.shifted.D.f ≫ J.schemeInclusion i) (CommAlgCat.of F (SeparableClosure F))

/-- A splitting of just the initial exponential, with the residual point
    commuting with the image of the covering group. -/
structure InitialSplit where
  b : isotropy (GeometricLie.Points (SeparableClosure F) D₀.upper.group)
    (extend (SeparableClosure F) D₀.upper.group J.X₀)
  fixed : ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, σ • b.val = b.val
  shift : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))
  commute : ∀ g, Commute shift (J.fromCover i g)
  base : B₀.parameter.E.exp (J.initial i) = J.fromCover i b.val * shift

namespace InitialSplit
variable {J i} (T : J.InitialSplit i)

theorem point (x : D₀.Classes) :
    ∃ g : Transporter (GeometricLie.Points (SeparableClosure F) D₀.upper.group)
        (extend (SeparableClosure F) D₀.upper.group J.X₀),
      (extend (SeparableClosure F) D₀.upper.group
        ((J.refinement i).pr ((J.refinement i).X x))).val =
          g.val • (extend (SeparableClosure F) D₀.upper.group J.X₀).val ∧
      pointExtend F (SeparableClosure F) D.G (D₀.unipotent i x) =
        J.fromCover i (g.val * T.b.val * g.val⁻¹) * T.shift := by
  obtain ⟨g, hg, hx⟩ := J.conjugate i x
  refine ⟨g, hg, (D₀.integral.row i x).exp.trans ?_⟩
  change D₀.integral.x i x = J.fromCover i g.val • J.initial i at hx
  change B₀.parameter.E.exp (D₀.integral.x i x) = _
  rw [hx, B₀.parameter.E.conjugate _ _ (J.initial_domain i), T.base, map_mul,
    map_mul, map_inv, ← mul_assoc, mul_assoc (J.fromCover i g.val * _),
    (T.commute g.val).inv_right.eq, ← mul_assoc]

end InitialSplit

namespace TorusData
variable {J i} {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {C₁ : J.toShift.shifted.PinnedChart T₀} (V : J.TorusData C₁ i)
  (r₀ : C₁.RootConditions)

theorem covering (g : GeometricLie.Points (SeparableClosure F) D₀.upper.group) :
    TorusAbelianization.projection (SeparableClosure F) (V.placement.choice V.sc)
      ((V.matchData.pinning r₀).i.incl g) = J.fromCover i g := by
  change (g ≫ V.matchData.f.hom.hom) ≫ (V.q ≫ V.δ).hom.hom =
    g ≫ (J.toShift.shifted.D.f ≫ J.schemeInclusion i).hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, V.matchData.square]

/-- The orbit expansion uses the integral row itself as its rational value. -/
def expansion (T : J.InitialSplit i) : OrbitExpansion (V.matchData.pinning r₀).i V.ab
    (fun x => (extend (SeparableClosure F) D₀.upper.group
      ((J.refinement i).pr ((J.refinement i).X x))).val) (D₀.unipotent i) (J.initialPoint i).val where
  b := T.b
  fixed := T.fixed
  shift := T.shift
  base := ((J.initialPoint i).property.trans T.base).trans
    (congrArg (· * T.shift) (V.covering r₀ T.b.val).symm)
  point x := by
    obtain ⟨g, hg, he⟩ := T.point x
    exact ⟨g, hg, he.trans (congrArg (· * T.shift) (V.covering r₀
      (g.val * T.b.val * g.val⁻¹)).symm)⟩

end TorusData
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
