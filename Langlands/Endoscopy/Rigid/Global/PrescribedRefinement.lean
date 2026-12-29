import Langlands.Endoscopy.Rigid.Global.PlusDescent
import Langlands.Endoscopy.Rigid.RefinementExistsProof

/-! # Refinement with a prescribed point of the quotient torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom]
  (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)

/-- A maximal torus of the quotient through which the pinned torus maps. -/
structure PinnedQuotient where
  target : Choice F XH.Gbar
  map : dH.torus ⟶ target.torus
  comm : dH.inclusion ≫ XH.q = CommGroupScheme.groupHom map ≫ target.inclusion

namespace PinnedQuotient

omit [IsSepClosure F K] in
include hXH in
theorem nonempty : Nonempty (PinnedQuotient (XH := XH) dH) := by
  obtain ⟨b, e, he⟩ := (pinnedChoice dH hXH.reductive).exists_torusFactorization
    (chosenChoice F XH.Gbar hXH.reductive_bar) XH.q
  exact ⟨b, e, he⟩

variable {dH} (b : PinnedQuotient (XH := XH) dH)

def choices : CompatibleChoices XH.q :=
  ⟨pinnedChoice dH hXH.reductive, b.target, b.map, b.comm⟩

/-- Pullback from the quotient torus to the pinned torus. -/
def pull (t : Multiplicative (b.target.lattice K) →* ℂˣ) : PinnedDualTorus dH :=
  t.comp (latticeMap (K := K) b.map).toAddMonoidHom.toMultiplicative

/-- Evaluate a plus character on cocharacters of this quotient torus. -/
def coordinates (s : ReductiveDualPlus hXH) : Multiplicative (b.target.lattice K) →* ℂˣ :=
  s.comp (PlusDescent.plusProject hXH (b.choices hXH)).toAddMonoidHom.toMultiplicative

theorem coordinates_injective : Function.Injective (b.coordinates hXH) := by
  intro s s' he
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy⟩ := PlusDescent.plusProject_surjective hXH (b.choices hXH) x.toAdd
  change s (ofAdd x.toAdd) = s' (ofAdd x.toAdd)
  rw [← hy]
  exact DFunLike.congr_fun he (ofAdd y)

theorem pull_coordinates (s : ReductiveDualPlus hXH)
    {p : cocharacterLattice dH.toSplitPinning.torus →ₗ[ℤ] fundamentalGroup F XH.G K hXH.reductive}
    (hp : IsPinnedProjection dH hXH.reductive p) :
    b.pull (b.coordinates hXH s) = pinnedCenter p (centerImage s) := by
  apply MonoidHom.ext
  intro x
  change s (ofAdd (PlusDescent.plusProject hXH (b.choices hXH)
    (latticeMap (b.choices hXH).torusMap x.toAdd))) = centerImage s (ofAdd (p x.toAdd))
  rw [PlusDescent.plusProject_map, hp.eq_comparison]
  rfl

variable [CharZero F]

/-- Prescribe the character of the quotient torus while retaining the
ordinary image. -/
theorem exists_of_pull (s : ReductiveDualPlus hXH)
    (t : Multiplicative (b.target.lattice K) →* ℂˣ)
    (ht : b.pull t = b.pull (b.coordinates hXH s)) :
    ∃ s' : ReductiveDualPlus hXH, centerImage s' = centerImage s ∧ b.coordinates hXH s' = t := by
  rw [b.pull_coordinates hXH s (isPinnedProjection_pinnedProjection dH hXH.reductive)] at ht
  obtain ⟨s', ⟨he, hval⟩, _⟩ := PlusDescent.existsUnique_plus hXH (b.choices hXH)
    (centerImage s) t (fun x => DFunLike.congr_fun ht (ofAdd x)) (centerImage_isGaloisFixedCenter s)
  exact ⟨s', he, MonoidHom.ext fun x => hval x.toAdd⟩

variable {WF : Type v} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}
  (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
  (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
  (dG : GaloisPinningData F K XG.G) (jG : PinnedDualTorus dG →* ComplexGL L.n)
  (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
  [LocallyOfFiniteType XH.G.X.hom]
  (jH : PinnedDualTorus dH →* ComplexGL L.n)
  (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (ζ : XG.Z ≅ XH.Z)

/-- For an ordinary datum with trivial cocycle, any specified quotient
torus point over the endoscopic element determines one refinement. -/
theorem existsUnique_refinement
    (hred : L.IsReductiveModel) (hdense : DenseRange q)
    (hG : IsDualGroupData L.group dG q jG xG) (hH : IsEndoscopicGroup D dH q jH xH)
    (hT : IsCompatibleDualTori dG dH jG jH ℓ)
    (hZ : IsCanonicalCenterEmbedding dG dH ℓ XG.z (ζ.hom ≫ XH.z))
    (hcoc : ∀ w, D.cocycle w = 1)
    (t : Multiplicative (b.target.lattice K) →* ℂˣ) (ht : jH (b.pull t) = D.s) :
    ∃! s : ReductiveDualPlus hXH,
      IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s ∧
        b.coordinates hXH s = t := by
  obtain ⟨s₀, hs₀⟩ := refinementExists F K WF L D q XG dG jG xG XH hXH dH jH xH ℓ ζ
    hred hdense hXH.isCentralIsogeny hG hH hT hZ hcoc
  obtain ⟨p, hp, hp₀⟩ := hs₀.image
  have he : b.pull t = b.pull (b.coordinates hXH s₀) := by
    apply hH.injective
    rw [b.pull_coordinates hXH s₀ hp]
    exact ht.trans hp₀.symm
  obtain ⟨s, hs, hst⟩ := b.exists_of_pull hXH s₀ t he
  refine ⟨s, ⟨⟨hG, hH, hT, hZ, p, hp, ?_⟩, hst⟩, fun s' hs' =>
    b.coordinates_injective hXH (hs'.2.trans hst.symm)⟩
  rw [hs, hp₀]

end PinnedQuotient

end Langlands.Endoscopy.Rigid.Global
