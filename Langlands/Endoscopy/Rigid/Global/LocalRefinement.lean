import Langlands.Endoscopy.Rigid.Global.DerivedKernel
import Langlands.Endoscopy.Rigid.Global.CommonLift
import Langlands.Endoscopy.Rigid.Global.PrescribedRefinement

/-! # The refined element formed from one common lift and two local factors -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data TransferFactor
open Stabilization.Elliptic DualTorusLift QuotientCoordinates

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {B : CoverDiagram G} {a : CompatibleChoices B.p}
  {k : Type} [Field k] [CharZero k] {XH : ReductiveObject k} [IsAffineHom XH.G.X.hom]
  {dH : GaloisPinningData k (AlgebraicClosure k) XH.G}
  {b : PinnedQuotient (XH := XH) dH}

local notation "K" => AlgebraicClosure F
local notation "E" => AlgebraicClosure k

/-- Comparison on the ordinary tori, including the copy of the finite
central subgroup on geometric points. -/
structure LocalTorusComparison (B : CoverDiagram G) (a : CompatibleChoices B.p)
    (h : XH.IsValid E) (b : PinnedQuotient (XH := XH) dH) where
  units : Kˣ →* Eˣ
  equiv : (b.choices h).source.lattice E ≃ₗ[ℤ] a.source.lattice K
  center : B.MapsCenter a (b.choices h) equiv.toLinearMap units

namespace LocalTorusComparison

variable {h : XH.IsValid (AlgebraicClosure k)} (u : LocalTorusComparison B a h b)

/-- The unique extension to cocharacters of the quotient torus. -/
def extend : b.target.lattice E →ₗ[ℤ] a.target.lattice K × FreePart (a.source.corootImage K) :=
  (existsUnique_of_mapsKernel (b.choices h) a u.equiv.toLinearMap u.units h
    (B.mapsKernel a (b.choices h) _ _ h u.center)).exists.choose

theorem extend_map (x : (b.choices h).source.lattice E) :
    u.extend (latticeMap b.map x) = joint (a.source.corootImage K) a.adjointLattice (u.equiv x) :=
  (existsUnique_of_mapsKernel (b.choices h) a u.equiv.toLinearMap u.units h
    (B.mapsKernel a (b.choices h) _ _ h u.center)).exists.choose_spec x

/-- Ordinary dual torus comparison in the direction from `G` to `H`. -/
def pull (t : TorusDualPoints a.source) : PinnedDualTorus dH :=
  t.comp u.equiv.toLinearMap.toAddMonoidHom.toMultiplicative

variable {M : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {W : Type} [Group W] [TopologicalSpace W] {π : W →* Gal(AlgebraicClosure F/F)}
  {V : Type} {Wv : V → Type} [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]
  {f : ∀ i, Wv i →ₜ* W} {D : GlobalStandardEndoscopicDatum (M.weilPullback π) f}
  {m : DualModel F G M} {l : CommonLift D m a} {i : V}
  {c : CentralAdjustment (D.localizeStandard i)} (r : l.LocalFactors c)

/-- The point `(s_sc · ẏ', y'')` in the dual quotient torus of `H`. -/
def barPoint : Multiplicative (b.target.lattice E) →* ℂˣ :=
  (l.sc * r.parts.sc).comp ((LinearMap.fst ℤ _ _).comp u.extend).toAddMonoidHom.toMultiplicative *
    r.parts.connected.comp ((LinearMap.snd ℤ _ _).comp u.extend).toAddMonoidHom.toMultiplicative

theorem barPoint_apply (x : b.target.lattice E) :
    u.barPoint r (ofAdd x) = (l.sc * r.parts.sc) (ofAdd (u.extend x).1) *
      r.parts.connected (ofAdd (u.extend x).2) := rfl

theorem pull_barPoint : b.pull (u.barPoint r) = u.pull r.projected := by
  apply MonoidHom.ext
  intro x
  change u.barPoint r (ofAdd (latticeMap b.map x.toAdd)) = _
  rw [barPoint_apply, u.extend_map]
  rfl

local notation "Lv" => MatrixLGroup.weilPullback (M.weilPullback π)
  (ContinuousMonoidHom.toMonoidHom (f i))

/-- The two ordinary dual torus embeddings agree up to conjugation inside
the endoscopic dual group. -/
def Matches (l : CommonLift D m a) (i : V) (jH : PinnedDualTorus dH →* ComplexGL M.n) : Prop :=
  ∃ x : ComplexGL M.n, x ∈ (D.localizeStandard i).dual ∧
    ∀ t, jH (u.pull t) = x * (l.g⁻¹ * m.embed a.source t * l.g) * x⁻¹

variable (jH : PinnedDualTorus dH →* ComplexGL M.n)

theorem barPoint_image (hm : u.Matches l i jH) (hc : CenterSemisimple Lv) :
    jH (b.pull (u.barPoint r)) = (c.datum hc).s := by
  obtain ⟨x, hx, he⟩ := hm
  have hcomm := (c.datum hc).commute_s_of_mem_dual (g := x) hx
  let s : ComplexGL M.n := (c.datum hc).s
  change s * x = x * s at hcomm
  have hproj : l.g⁻¹ * m.embed a.source r.projected * l.g = s := r.projected_datum hc
  rw [pull_barPoint, he, hproj, ← hcomm, mul_inv_cancel_right]

/-- The prescribed local factorization gives precisely one refinement
with these quotient torus coordinates. -/
theorem existsUnique_local
    (hm : u.Matches l i jH) (hc : CenterSemisimple Lv)
    (q : Wv i →* Gal(E/k))
    (XG : ReductiveObject k) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (dG : GaloisPinningData k E XG.G) (jG : PinnedDualTorus dG →* ComplexGL M.n)
    (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL M.n)
    [LocallyOfFiniteType XH.G.X.hom]
    (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL M.n)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (ζ : XG.Z ≅ XH.Z) (hred : (Lv).IsReductiveModel) (hdense : DenseRange q)
    (hG : IsDualGroupData (Lv).group dG q jG xG)
    (hH : IsEndoscopicGroup (c.datum hc) dH q jH xH)
    (hT : IsCompatibleDualTori dG dH jG jH ℓ)
    (hZ : IsCanonicalCenterEmbedding dG dH ℓ XG.z (ζ.hom ≫ XH.z)) :
    ∃! s : ReductiveDualPlus h,
      IsRefinedEndoscopicDatum (c.datum hc) q XG dG jG xG XH h dH jH xH ℓ ζ s ∧
        b.coordinates h s = u.barPoint r :=
  b.existsUnique_refinement h (c.datum hc) q XG dG jG xG jH xH ℓ ζ hred hdense hG hH hT hZ
    (fun _ => rfl) (u.barPoint r) (u.barPoint_image r jH hm hc)

end LocalTorusComparison

end Langlands.Endoscopy.Rigid.Global
