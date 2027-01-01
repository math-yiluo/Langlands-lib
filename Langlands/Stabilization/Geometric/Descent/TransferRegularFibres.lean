import Langlands.Stabilization.Geometric.Descent.TransferLocalQuotients
import Langlands.Stabilization.Geometric.Descent.TransferCentralProduct

/-! # Regular transfer on a pair of Jordan slices -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme Filter Topology AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u w

namespace Langlands.Stabilization.Geometric.Descent.Transfer

variable {F : Type} [Field F] [NumberField F] {G H Q G' H' Q' : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {d : LocalDescendant q x k} {j' : G'.Indices S} {l : H'.Index}
    {q' : GlobalCentralExtension G' Q'} {x' : Q'.ComponentPoints S (q'.indicesAt S j')}
    {Z' : GlobalCentralTorus H'} {ζ' : Z'.Character} {χ' : q'.globalKernel.Character}
    {d' : LocalDescendant q' x' (H'.indices S l)}
    {J : JordanSlice d χ ζ} {L : JordanSlice d' χ' ζ'}
    {r : LocalQuotients Z' S l} {η₀ : Place F → ℂˣ}

/-- A finite regular transfer sum at each endoscopic sample. Each ordinary
 sample supplies both arguments on the ordinary slice. The translated
 factors precede removal of the two semisimple arguments. -/
structure RegularFibres (J : JordanSlice d χ ζ) (L : JordanSlice d' χ' ζ')
    (r : LocalQuotients Z' S l) (η₀ : Place F → ℂˣ) where
  fibre : L.Sample → Finset J.Sample
  shrinks : ∀ P : J.Sample → Prop, (∀ᶠ b in J.atOne, P b) →
    ∀ᶠ a in L.atOne, ∀ b ∈ fibre a, P b
  ambient : L.Sample → J.Sample → S → ℂ
  translated : L.Sample → J.Sample → S → ℂ
  descendant : L.Sample → J.Sample → S → ℂ
  quotient : ∀ᶠ a in L.atOne, ∀ b ∈ fibre a, ∀ v,
    ambient a b v = r.value v (H'.indices S l v) (a.y.val v) * translated a b v
  covariance : ∀ᶠ a in L.atOne, ∀ b ∈ fibre a, ∀ v,
    translated a b v = (η₀ v.val : ℂ) * descendant a b v

namespace RegularFibres

variable (P : RegularFibres J L r η₀)

/-- Limit along any regular branch with nonvanishing translated factors. -/
theorem tendsto_ratio {I : Type*} {W : Filter I} {a : I → L.Sample} {b : I → J.Sample}
    (ha : Tendsto a W L.atOne) (hb : ∀ᶠ i in W, b i ∈ P.fibre (a i))
    (hn : ∀ᶠ i in W, (∏ v, P.translated (a i) (b i) v) ≠ 0) :
    Tendsto (fun i => (∏ v, P.ambient (a i) (b i) v) / ∏ v, P.translated (a i) (b i) v)
      W (𝓝 r.limit) := by
  apply ((r.tendsto L).comp ha).congr'
  filter_upwards [ha.eventually P.quotient, hb, hn] with i h hi hz
  rw [Finset.prod_congr rfl (fun v _ => h (b i) hi v), Finset.prod_mul_distrib,
    mul_div_cancel_right₀ _ hz]
  rfl

variable {T : GeometricTests χ S} {U : GeometricTests ζ S} {A : DistributionBasis χ S T}
    {D : DistributionBasis ζ S U} {T' : GeometricTests χ' S} {U' : GeometricTests ζ' S}
    {A' : DistributionBasis χ' S T'} {D' : DistributionBasis ζ' S U'}
    {f : T.space} {t : U.space} {g : T'.space} {s : U'.space}

/-- Ordinary-to-stable transfer on the ambient regular germ, after
 localization of the ordinary test. -/
def Above (A : DistributionBasis χ S T) (A' : DistributionBasis χ' S T')
    (f : T.space) (g : T'.space) : Prop :=
  ∀ᶠ a in L.atOne, a.ambient.form A' .stable g =
    ∑ b ∈ P.fibre a, (∏ v, P.ambient a b v) * b.ambient.form A .ordinary f

/-- The corresponding regular formula for the centralizers, expressed in
 the test space of the endoscopic descendant. -/
def Below (D : DistributionBasis ζ S U) (D' : DistributionBasis ζ' S U')
    (t : U.space) (s : U'.space) : Prop :=
  ∀ᶠ a in L.atOne, a.descendant.form D' .stable s =
    ∑ b ∈ P.fibre a, (∏ v, P.descendant a b v) * b.descendant.form D .ordinary t

theorem regular (hf : P.Above A A' f g) (ht : P.Below D D' t s)
    (he : J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t)
    (hc : (∏ v : S, (η₀ v.val : ℂ)) = 1) :
    ∀ᶠ a in L.atOne, a.ambient.form A' .stable g =
      r.multiplier.value ⟨_, a.y.val⟩ * a.descendant.form D' .stable s := by
  rw [J.germ_eq_iff] at he
  filter_upwards [hf, ht, P.shrinks _ he, P.quotient, P.covariance] with a h₁ h₂ ho hq hz
  rw [h₁, h₂, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [ho b hb, Finset.prod_congr rfl (fun v _ => hq b hb v), Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun v _ => hz b hb v), Finset.prod_mul_distrib, hc, one_mul,
    mul_assoc]
  rfl

/-- Extended comparison on a derived stable unipotent coordinate. -/
theorem singular {Y : GroupScheme (Spec (CommRingCat.of F))} {z : rationalPoints Y}
    (m : CentralMultiplier.{u,w} z η₀) (hb : BoundedOutside S z)
    (hu : ∀ v ∉ S, UnramifiedValue z v (η₀ v))
    (hf : P.Above A A' f g) (ht : P.Below D D' t s)
    (he : J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t)
    (B : DerivedBasis D') (hi : B.i = l) (R : L.GermTransport A' D' .stable)
    (hs : ∃ s', r.multiplier.Acts s s') (b : ↥D'.Δunip) (h : b ∈ B.labels) :
    R.stable b g = r.limit * D'.endoscopic b.val s := by
  subst l
  obtain ⟨_, ha⟩ := hs
  exact ha.transport B R g (P.regular hf ht he (m.cancel hb hu)) b h

end RegularFibres
end Langlands.Stabilization.Geometric.Descent.Transfer
