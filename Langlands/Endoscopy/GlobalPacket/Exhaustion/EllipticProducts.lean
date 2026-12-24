import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointComparison
import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticOrbits

/-! # Separated comparison at an ordinary elliptic parameter -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe a b e u v p r g d w m n
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
  {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type b} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {E : Type e} (B : HeckeSystem X E) (Y : B.Classes)
  {S : Finset (FinitePlace F)} (h : X.V ⊆ S)

namespace OccurrenceModel
open Selected
variable {σ : HeckeData.Symmetries F X.G} (O : OccurrenceModel.{v,p,r,g,d,w} X σ)
  {V : Type u} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
  (test : V →ₗ[ℂ] X.Level S) (z : ∀ p, (O.P (.inr p)).Occ → ℂ)
  (trace : V →L[ℂ] (O.InfiniteTuple → ℂ)) (W : Set V)

/-- The ordinary elliptic lift orbits contributing at this level. Enlarge
`active` if needed to list all data supporting a lift. -/
structure EllipticData (S : Finset (FinitePlace F)) where
  data : Finset E
  covers : B.active S ⊆ data
  orbits : EllipticOrbits.{m,n} (↥data) O.C O.Γ
  iota : ∀ j : data, B.iota j.val = orbits.weight j
  two : ∀ s : O.Γ, s + s = 0
  distinguished : O.Γ
  sign : ∀ j, orbits.Lift j → ℂ
  sign_eq : ∀ j p, sign j p = O.ε (distinguished + orbits.element j p)

variable {D q t c H B Y h O test z trace W}
  (R : O.EllipticData.{e,v,p,r,g,d,w,m,n} B S)

/-- Test values of the stable expansion, with each local transfer normalized
up to scalars satisfying a product formula. -/
structure EllipticData.Values (q : ↥(X.U.CA X.D) → Q) (c : Q) (Y : B.Classes)
    (y : B.Tests) (L : ∀ v : Place F, (O.P v).Occ → ℂ) where
  value : ∀ j, R.orbits.Lift j → Place F → ℂ
  scalar : ∀ j, R.orbits.Lift j → Place F → ℂ
  outside : ∀ j ∈ R.data, j ∉ B.active S → y j = 0
  stable : ∀ j : R.data,
    (B.Y j.val).component (q ∘ (B.M j.val).T.transfer.val) (Y j.val) c (y j.val) =
      ∑ p : R.orbits.Lift j, (R.orbits.parts j p : ℂ)⁻¹ * (R.sign j p *
        ∏ v ∈ Finset.univ.disjSum S, value j p v)
  normalize : ∀ j p, ∏ v ∈ Finset.univ.disjSum S, scalar j p v = 1
  transfer : ∀ j p, ∀ v ∈ Finset.univ.disjSum S, value j p v = scalar j p v *
    ∑ i : (O.P v).Occ, (O.P v).pairing i (O.loc v (R.distinguished + R.orbits.element j p)) * L v i

variable {R} {y : B.Tests} {L : ∀ v : Place F, (O.P v).Occ → ℂ}

/-- Each lift gives the translated product of the ambient character sums. -/
theorem EllipticData.Values.product (U : R.Values q c Y y L) (j : R.data) (p : R.orbits.Lift j) :
    ∏ v ∈ Finset.univ.disjSum S, U.value j p v =
      ∏ v ∈ Finset.univ.disjSum S, ∑ i : (O.P v).Occ,
        (O.P v).pairing i (O.loc v (R.distinguished + R.orbits.element j p)) * L v i := by
  rw [Finset.prod_congr rfl (U.transfer j p),Finset.prod_mul_distrib,U.normalize,one_mul]

/-- The count applies to the actual sum of weighted Hecke components. -/
theorem EllipticData.Values.weighted_eq (U : R.Values q c Y y L) :
    weighted q c B Y S y = projectedTrace O.C O.ε (fun s =>
      ∏ v ∈ Finset.univ.disjSum S, ∑ i : (O.P v).Occ, (O.P v).pairing i (O.loc v s) * L v i) := by
  let f := fun j => B.iota j * (B.Y j).component (q ∘ (B.M j).T.transfer.val) (Y j) c (y j)
  calc
    _ = ∑ j ∈ R.data, f j := by
      refine Finset.sum_subset R.covers fun j hj hja => ?_
      simp [U.outside j hj hja]
    _ = ∑ j : R.data, f j.val := (Finset.sum_attach _ f).symm
    _ = _ := by
      rw [← R.orbits.project O.ε R.distinguished _ R.two]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]
      rw [R.iota j,U.stable j]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by rw [R.sign_eq,U.product]

/-- The stable formula and local transfer supply the separated input to the
joint comparison. The proper spectrum is excluded at the chosen fibre. -/
theorem WeightedProducts.of_elliptic (R : O.EllipticData.{e,v,p,r,g,d,w,m,n} B S)
    {C : X.U.ClassParts X.D} {M : X.Level S → ℂ}
    (hc : H.Comparison.{a,b,0,e} (D.level S h) q t c C M)
    (he : H.EmptyProper (D.level S h) ((D.level S h).fibre (q ∘ classOf) t c))
    (hW : ∀ b ∈ W, ∃ (y : B.Tests) (L : ∀ v : Place F, (O.P v).Occ → ℂ),
      B.Matching S (test b) y ∧
      (∀ i, trace b i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v)) ∧
      (∀ p ∈ S, z p = L (.inr p)) ∧ Nonempty (R.Values q c Y y L)) :
    O.WeightedProducts D q t c H B Y h test z trace W := by
  intro b hb
  obtain ⟨y,L,hm,ht,hz,⟨U⟩⟩ := hW b hb
  refine ⟨y,L,hm,ht,hz,?_⟩
  have hp : proper D q t c H h (test b) = 0 := (hc _).2.2.2.2.1 he
  rw [hp,add_zero]
  exact U.weighted_eq

end OccurrenceModel
end Langlands.Endoscopy.GlobalPacket.Exhaustion
