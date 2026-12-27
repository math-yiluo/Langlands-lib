import Langlands.Endoscopy.Tempered.CriticalAmbientStatement

/-! # The critical twisted comparison from the adelic pair identity -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.Tempered
open Generic Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Coefficient FibreComparison TwistedBalance
open LevelComparison

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe V₁ p₁ p₂ p₃ r₁ u₁ v₁ w₁
open Filter HeckeOrigin Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global
open Spectral.AdelicTwist.Stability

namespace CriticalRow

/-- Keeping the subgroup and element fixed permits a change of prescribed cocycle
without any change to the centre models or Arthur coefficient. -/
private theorem same_coefficient {F : Type} [Field F] [NumberField F]
    {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a b : W → ComplexGL L.n} {D : EndoscopicDatum L a} {D' : EndoscopicDatum L b}
    (A : Coefficient.GlobalData F D) (hb : IsCocycle L.toMatrixLGroup b)
    (hg : D'.group = D.group) (hs : D'.s = D.s) :
    ∃ A' : Coefficient.GlobalData F D', A'.projection = A.projection ∧
      HEq A'.G A.G ∧ HEq A'.H A.H ∧ arthurCoefficient A = arthurCoefficient A' := by
  cases D
  cases D'
  dsimp only at hg hs
  subst_vars
  exact ⟨⟨A.elliptic, hb, A.projection, A.continuous, A.dense, A.G, A.H, A.pull,
    A.twist, A.θ, A.descends, A.semisimple⟩, rfl, HEq.rfl, HEq.rfl, rfl⟩

end CriticalRow

set_option maxHeartbeats 2400000 in
theorem criticalAmbient :
    CriticalAmbientStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} := by
  intro adelic laws param cor desc term sum compare split joints ordinary discrete twist balance
    sigma fibres level sums weyl endo h P E assembled deg Z _ _ D K ram Idx θ S Idx₀ Δ O B₀ P₀
    C₀ M r₀ N d I R ε artin orbital inversion inputs admiss expand realizes displays family sizes
    mw separates H φ t c L
  obtain ⟨_, _, _, _, _, _, weight, _, stab⟩ := adelic laws P₀ C₀ M r₀ N d I R ε artin orbital
    inversion inputs admiss expand realizes displays family sizes mw
  have nonsimple : 1 < φ.val.val.card := by
    change 1 < E.setting.seed.card
    rw [E.seed]
    obtain ⟨j, hj⟩ := E.L.repeated
    exact lt_of_lt_of_le (by rwa [assembled.mult]) (Multiset.count_le_card (E.simple.entry j) _)
  have coeff (j : B₀.J) : H.iota j = (arthurCoefficient (B₀.globalData j) : ℂ) := by
    let l := laws.centre
    have hw := (l.weights l.comparison l.determinant l.kernel l.indices l.even l.orders
      l.cyclic l.products (B₀.globalData j) P₀.reductive (P₀.cartan j)).2 _ P₀.model
    exact (weight j).trans (congrArg (fun z : ℚ => (z : ℂ)) hw.2.2.2.2.1)
  obtain ⟨C, R', C', expansion, spec, proper⟩ :=
    param cor laws.levels desc term sum compare split laws.fixed joints ordinary discrete
      D H I R P₀.forms stab
  refine ⟨nonsimple, coeff, C, R', C', expansion, spec, ?_⟩
  intro J matched e R₀ _ ξ ψ trivialOn square red conn
  have geo := twist balance sigma fibres split laws.fixed joints ordinary laws.levels discrete
    level sums weyl endo h E assembled deg J e ξ trivialOn square red conn
  obtain ⟨A, proj, g, h', eq⟩ := CriticalRow.same_coefficient (B₀.globalData e.val)
    (B₀.datum e.val).isCocycle (matched e.val).1 (matched e.val).2
  refine ⟨⟨A, proj, g, h', (coeff e.val).trans (congrArg (fun z : ℚ => (z : ℂ)) eq)⟩,
    geo.2.1, ?_⟩
  intro T Y M₀ sign regular elliptic
  suffices ∃ X : TwistedBalance.Expansion J φ M₀ C h T,
      X.scale = (1 / 2 : ℂ) * ((Y.sign : ℤ) : ℂ) ∧ X.value = Y.value from
    ⟨this, balance sigma fibres h J φ M₀ C ψ T square geo.1 red conn spec this.choose⟩
  refine (level sums weyl endo).2 L J φ M₀ C h T Y ?_ elliptic
  intro f
  let Q := fun V (δ : HeckeJoint Z V) => ∀ fV : Z.Level V, includeLevel fV = f →
    Nonempty (RegularAt.{p₁,p₂,0,0} L δ (δ.fibre (id ∘ classOf) t c) fV (I := Unit)
      (S := fun _ => T.fibre) (fun _ => Y.weyl) 1 2 sign (fun _ => Y.op f))
  have ht := (cor laws.levels desc term sum compare D).1 φ
  have use := proper L φ separates nonsimple.ne' Q
  have freq : ∃ᶠ V : Finset (FinitePlace E.setting.K) in atTop,
      ∃ δ : HeckeJoint Z V, Q V δ ∧ L.AtRadius δ t (I t) ∧ L.DiscreteBlocks D δ := by
    apply (displays.and_eventually (regular f)).mono
    rintro V ⟨⟨U, radius⟩, good⟩
    obtain ⟨blocks, values⟩ := good U radius
    exact ⟨joint C₀ N U, values, radius t ht, blocks⟩
  obtain ⟨V, fV, δ, hf, reg, cmp, vanish, _⟩ := (use freq f).exists
  exact ⟨V, fV, δ, hf, cmp, vanish, reg fV hf⟩

end Langlands.Endoscopy.Tempered
