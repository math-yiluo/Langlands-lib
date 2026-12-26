import Langlands.Endoscopy.Weighted.FacetNormalizerTransfer
import Langlands.Endoscopy.Weighted.FacetFixer
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.FacetSpecial
import Langlands.Endoscopy.Weighted.FacetCarryingLattices

/-! # Paired motion of torus normalizers in two fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- Two fields: an element normalizing the maximal split torus of the chart
apartment has a partner in the second field, again normalizing the maximal
split torus of its chart apartment, which moves the positions of the two
transports in the same way, both in the chart and in the enclosing chart, and
acts in the same way on leading terms. This is a chart formulation of the map
`n ↦ n_F` of Waldspurger C, Proposition 3.8 and §3.9, with its compatibility
with the actions on the apartment and the Lie analogue of diagram 3.9(4) used
in §5.3 and §6.9. -/
def NormalizerPairedMotionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {W : Words I} {t : Transport R k} {t₀ : Transport R₀ k} {h : R ⊆ R₀}
    {C : Chart R P} {C₀ : Chart R₀ P} {E : Chart R P'} {E₀ : Chart R₀ P'}
    {j : C.G ⟶ C₀.G} {j' : E.G ⟶ E₀.G},
    t₀.Restricts t h →
    C.Realizes t → E.Realizes t → C₀.Realizes t₀ → E₀.Realizes t₀ →
    C.NormalizedBy W → E.NormalizedBy W → C₀.NormalizedBy W → E₀.NormalizedBy W →
    C₀.Restricts C h j → E₀.Restricts E h j' →
    C.MaxApartment → E.MaxApartment → C₀.MaxApartment → E₀.MaxApartment →
  ∀ (f : C.Coordinates) (f₀ : C₀.Coordinates) (b : E.Coordinates) (b₀ : E₀.Coordinates)
    (m : rationalPoints C.G), C.NormalizesSplitTorus m →
  ∃ m' : rationalPoints E.G, E.NormalizesSplitTorus m' ∧
    (∀ v w : ToralPoint D ℚ, t.Position v → t.Position w →
      C.Carries v w m → E.Carries v w m') ∧
    (∀ v w : ToralPoint D ℚ, t.Position v → t.Position w → t₀.Position v → t₀.Position w →
      C₀.Carries v w (rationalPoints.map j m) → E₀.Carries v w (rationalPoints.map j' m')) ∧
    (∀ v w : ToralPoint D ℚ, t.Position v → t.Position w → C.Carries v w m →
      ∀ (d : ℚ) (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
        (hX : X ∈ f.lattice v d) (hY : Y ∈ b.lattice v d)
        (hX' : m • X ∈ f.lattice w d) (hY' : m' • Y ∈ b.lattice w d),
        f.leading v d ⟨X, hX⟩ = b.leading v d ⟨Y, hY⟩ →
        f.leading w d ⟨m • X, hX'⟩ = b.leading w d ⟨m' • Y, hY'⟩) ∧
    (∀ v w : ToralPoint D ℚ, t.Position v → t.Position w → t₀.Position v → t₀.Position w →
      C₀.Carries v w (rationalPoints.map j m) →
      ∀ (d : ℚ) (X : RationalLie.Space C₀.G) (Y : RationalLie.Space E₀.G)
        (hX : X ∈ f₀.lattice v d) (hY : Y ∈ b₀.lattice v d)
        (hX' : rationalPoints.map j m • X ∈ f₀.lattice w d)
        (hY' : rationalPoints.map j' m' • Y ∈ b₀.lattice w d),
        f₀.leading v d ⟨X, hX⟩ = b₀.leading v d ⟨Y, hY⟩ →
        f₀.leading w d ⟨rationalPoints.map j m • X, hX'⟩ =
          b₀.leading w d ⟨rationalPoints.map j' m' • Y, hY'⟩)

/-- A graded motion is transported along a partner element which carries the
same positions and acts in the same way on leading terms, provided the source
grade is the full range of the leading terms. -/
theorem Chart.GradedMotion.of_partner {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r}
    [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {C : Chart R P} {E : Chart R P'} {f : C.Coordinates} {b : E.Coordinates}
    {t : Transport R k} {v w : ToralPoint D ℚ} {g : rationalPoints C.G}
    {g' : rationalPoints E.G} {τ : ∀ d, t.grade v d ≃+ t.grade w d}
    (hg : Chart.GradedMotion f v w g τ) (hrange : ∀ d, t.grade v d ≤ (f.leading v d).range)
    (hc : E.Carries v w g')
    (hl : ∀ (d : ℚ) (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
        (hX : X ∈ f.lattice v d) (hY : Y ∈ b.lattice v d)
        (hX' : g • X ∈ f.lattice w d) (hY' : g' • Y ∈ b.lattice w d),
        f.leading v d ⟨X, hX⟩ = b.leading v d ⟨Y, hY⟩ →
        f.leading w d ⟨g • X, hX'⟩ = b.leading w d ⟨g' • Y, hY'⟩) :
    Chart.GradedMotion b v w g' τ where
  carries := hc
  lattice d Y := hc.smul_mem_lattice_iff b d Y
  leading d Y a ha := by
    obtain ⟨X, hX⟩ := hrange d a.property
    rw [← hg.leading d X a hX]
    exact (hl d X.val Y.val X.property Y.property _ _ (hX.trans ha.symm)).symm

/-- The transfer of normalizer realizations of cell targets follows from the
paired motion of torus normalizers. -/
theorem normalizerTransfer_of_pairedMotion
    (H : NormalizerPairedMotionStatement.{i,x,y,r,u,u'}) :
    NormalizerTransferStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t₀ t v₀ v N
    hN hD _ _ ht₀v _ htv₀ htv Y Y' Y₀ Y₀' Z Z₀ U₀ U₀' U U' i i' c m hm hmS
  obtain ⟨m', hm'S, hA, hB, hC, hD'⟩ := H hN hD (W := W) i.transport Y.realizes Y'.realizes
    Y₀.realizes Y₀'.realizes Y.words Y'.words Y₀.words Y₀'.words i.restricts i'.restricts
    Y.base.special.maxApartment Y'.base.special.maxApartment
    Y₀.base.special.maxApartment Y₀'.base.special.maxApartment Y.f Y₀.f Y'.f Y₀'.f m hmS
  obtain ⟨hint, hmove, houter⟩ := hm
  refine ⟨m', ⟨?_, ?_, ?_⟩, hm'S⟩
  · exact (Y'.base.points m').mpr (Chart.carries_self_iff.mp
      (hA v₀ v₀ htv₀ htv₀ (Chart.carries_self_iff.mpr ((Y.base.points m).mp hint))))
  · exact hmove.of_partner (fun d => (U.compact.range_eq d).ge)
      (hA v c.target htv c.position hmove.carries)
      (hC v c.target htv c.position hmove.carries)
  · exact houter.of_partner (fun d => (U₀.compact.range_eq d).ge)
      (hB v c.target htv c.position ht₀v c.outerPosition houter.carries)
      (hD' v c.target htv c.position ht₀v c.outerPosition houter.carries)

end Langlands.Endoscopy.Weighted.Facet
