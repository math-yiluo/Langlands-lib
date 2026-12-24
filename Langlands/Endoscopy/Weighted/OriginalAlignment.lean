import Langlands.Endoscopy.Weighted.LeviPreimageDescent
import Langlands.Endoscopy.Weighted.DiagramMatchingConstruction
import Langlands.Endoscopy.Weighted.DiagramAmbientRestriction
import Langlands.GroupScheme.Reductive.PinnedInnerWeylCriterion
import Langlands.GroupScheme.Adjoint.ExistenceProof

/-! # Alignment of the original Levi after integral repositioning -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.Unramified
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
  {v₀ : DiagramPinned F (SeparableClosure F)}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {J : DiagramJordan D gamma} {Q₁ : DiagramUnramified O J.ε} {A₁ : DiagramLeviPosition L v₀}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DiagramAmbientRestriction

/-- An isomorphism on the pinned group that fixes the torus pointwise
has trivial Weyl action and lifts to inner conjugation. -/
private theorem torus_inner {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (φ : G ≅ G) (h : p.inclusion ≫ φ.hom = p.inclusion) :
    ∃ z : rationalPoints G, G.innerIso z = φ := by
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence K G p.isConnectedReductive
  have hf : p.inclusion ≫ φ.hom =
      CommGroupScheme.groupHom (Iso.refl p.torus).hom ≫ p.inclusion := by
    rw [h]
    exact (Category.id_comp _).symm
  obtain ⟨x, hx⟩ := (p.exists_adjointPoint_iff_mem_weylGroup hq φ (Iso.refl p.torus) hf 1
    (fun χ => by simp)).mpr (one_mem _)
  exact (IsFppfLocallyInner.of_adjointPoint q hq.isFppfQuotient hq.innerAction
    hq.innerAction_restrict x hx).exists_innerIso_of_isAlgClosed

variable (A : DiagramAmbientRestriction Q₁ L U)
    (T : DiagramMatchingConstruction C M j J Q₁ U A₁)

/-- The original Levi inclusion in the coordinates of the matching family. -/
def originalLevi : T.n.group ⟶ A.R := T.alignment.right.hom ≫ A.i

theorem target_eq : T.charts.target = A.charts.target := by
  have h : T.charts.second.hom = A.charts.second.hom := by
    apply IsSplitTorus.hom_ext_of_cocharacters_over_field
      (A := g.pin.toSplitPinning.torus) g.pin.isSplitTorus
    intro l
    apply T.comparison.injective
    rw [T.charts.second_eq, A.charts.second_eq]
  unfold DiagramUnramifiedCharts.target
  rw [h]

/-- The torus transport determines the matching isomorphism up to inner
conjugacy, even when its position has been changed in the rational group. -/
theorem inner (τ : (𝔹).obj T.n.group ≅ (𝔹).obj Q₁.point.twist.D)
    (hτ : τ.hom ≫ (𝔹).map A.i ≫ A.right.hom = (𝔹).map T.lower.incl) :
    ∃ z : rationalPoints ((𝔹).obj Q₁.point.twist.D),
      τ.hom ≫ (((𝔹).obj Q₁.point.twist.D).innerIso z).hom = (𝔹).map T.alignment.right.hom := by
  obtain ⟨d, hd, a, -, ha⟩ := T.alignment.second
  let H₀ := (𝔹).obj Q₁.point.twist.D
  let b : rationalPoints H₀ := (baseChangeCoeffEquiv F Ω Q₁.point.twist.D).symm (1 * a)
  let θ := τ ≪≫ H₀.innerIso b
  let f := (𝔹).mapIso T.alignment.right
  have ht : CommGroupScheme.groupHom d.hom ≫ T.n.pin.toSplitPinning.inclusion ≫ τ.hom =
      T.charts.target := by
    apply (A.original.baseChange (algebraBaseMap F Ω)).hom_ext
    apply (cancel_mono A.right.hom).mp
    simp only [Category.assoc, hτ, A.target_eq T, A.target]
    apply DiagramAmbientComparisons.torus_ext (T := g.pin.toSplitPinning.torus) g.pin.isSplitTorus
    intro y
    rw [← Category.assoc (CommGroupScheme.groupHom y) (CommGroupScheme.groupHom d.hom)]
    change CommGroupScheme.groupHom (y ≫ d.hom) ≫ _ = _
    rw [hd, T.lower.torus]
    exact congrArg (fun l : g.datum.Y => CommGroupScheme.groupHom l ≫
      g.pin.toSplitPinning.inclusion) (T.second y)
  have ht' : T.n.pin.toSplitPinning.inclusion ≫ f.hom =
      T.n.pin.toSplitPinning.inclusion ≫ θ.hom := by
    have hd' : CommGroupScheme.groupHom d.inv ≫ CommGroupScheme.groupHom d.hom = 𝟙 _ := by
      change CommGroupScheme.groupHom (d.inv ≫ d.hom) = _
      rw [d.inv_hom_id]
      rfl
    rw [← Category.id_comp (T.n.pin.toSplitPinning.inclusion ≫ f.hom), ← hd', Category.assoc]
    change CommGroupScheme.groupHom d.inv ≫ CommGroupScheme.groupHom d.hom ≫
      T.n.pin.toSplitPinning.inclusion ≫ (𝔹).map T.alignment.right.hom = _
    rw [ha, ← ht, Category.assoc, ← Category.assoc (CommGroupScheme.groupHom d.inv),
      hd', Category.id_comp, Category.assoc]
    rfl
  have hfix : T.n.pin.toSplitPinning.inclusion ≫ (f ≪≫ θ.symm).hom =
      T.n.pin.toSplitPinning.inclusion := by
    rw [Iso.trans_hom, ← Category.assoc, ht', Category.assoc, Iso.symm_hom, Iso.hom_inv_id,
      Category.comp_id]
  obtain ⟨x, hx⟩ := torus_inner T.n.pin.toSplitPinning _ hfix
  have hx' : (((𝔹).obj T.n.group).innerIso x).hom ≫ θ.hom = f.hom := by
    rw [hx, Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  rw [innerIso_hom_comp] at hx'
  refine ⟨(x ≫ θ.hom.hom.hom) * b, ?_⟩
  rw [innerIso_mul_hom, ← Category.assoc]
  exact hx'

/-- An original face square gives a geometric alignment over the rational
Levi in the matching coordinates. -/
theorem aligned (τ : (𝔹).obj T.n.group ≅ (𝔹).obj Q₁.point.twist.D)
    (hτ : τ.hom ≫ (𝔹).map A.i ≫ A.right.hom = (𝔹).map T.lower.incl) :
    LeviPreimage.Aligned Ω T.lower.incl (A.originalLevi T) := by
  obtain ⟨z, hz⟩ := A.inner T τ hτ
  refine ⟨A.right.symm ≪≫ ((𝔹).obj A.R).innerIso (z ≫ ((𝔹).map A.i).hom.hom), ?_⟩
  unfold originalLevi
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, ← hτ, ← hz, Category.assoc,
    innerIso_hom_comp, Iso.hom_inv_id_assoc]

end DiagramAmbientRestriction
end Langlands.Endoscopy.Weighted
