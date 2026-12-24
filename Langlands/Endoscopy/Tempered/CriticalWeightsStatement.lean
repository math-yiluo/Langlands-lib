import Langlands.Endoscopy.Tempered.CriticalRealizationStatement

/-! # Critical coefficients in the prescribed determinant coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open MokComponents WeakGlobalization Generic Parameter Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ M

/-- Use the same lift and the same determinant coordinates as the global forms.
The unitary elliptic subset uses the prescribed labeling, including when there
is just one double plane. -/
def CriticalWeightsStatement : Prop :=
  StandardRowStatement.{u,v,w,i,g,r,o,a,I,x} → BarredWeightsStatement.{U₁,V₁,I} →
  CriticalCoefficientsStatement.{U₁,V₁} → KerOneStatement → KappaOrdersStatement.{U₁} →
  PlaneWeightsStatement.{U₁,V₁,I} → CriticalComponentsStatement.{U₁,V₁,I} →
  ComponentSignsStatement.{U₁,V₁,I} → TorusEllipticStatement.{I} → PlaneBlocksStatement.{U₁,V₁,I} →
  MokSignsStatement.{I,I} → WeylWeightsStatement → RankOneStatement.{U₁,V₁} →
  ∀ (h : SigmaStatement) {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group)
    (A : E.Realization J e ξ) (T : A.Selection)
    (D₀ : Coefficient.GlobalData E.setting.K (J.datum e.val)), StandardModel.SimpleTwist D₀ →
    let ψ := CriticalRow.genericImage (datumLGroup (J.datum e.val)) ξ
    ∀ (B : Barred ψ.centralizer (fixedG (datumLGroup (J.datum e.val)).untwisted))
      (ρ : E.L.signs.raw →+ Additive ψ.Components), ReadsDeterminants T.det ρ →
      (∀ ρ', ReadsDeterminants T.det ρ' → ρ' = ρ) ∧
      (∀ α β : E.A.S ≃ ψ.Components, (∀ a, α (E.A.project a) = (ρ a).toMul) →
        (∀ a, β (E.A.project a) = (ρ a).toMul) → α = β) ∧
      (∀ {κ : Type} (odd : κ → Bool) (tag : κ → E.index), E.L.signs.MokLabels odd tag →
        (∃! loc, ReadsLabels ρ odd tag loc) ∧
        ∀ loc, ReadsLabels ρ odd tag loc → T.det.ReadsUnitary odd tag loc.symm) ∧
      (E.regime = .regular →
        (∃ c : ℚ, 0 < c ∧ HasBarredWeight D₀ ψ B h c) ∧
        (Subsingleton (J.datum e.val).Out → ∀ q r : ℕ, q ≤ r →
          ∀ tag : Fin r → E.index, E.L.signs.MokLabels (odd1 q r) tag →
          (∀ i, E.L.signs.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < q) →
          ∀ loc, ReadsLabels ρ (odd1 q r) tag loc →
            HasBarredWeight D₀ ψ B h (1 / 2 ^ (q + r - tIndex q r + 1)) ∧
            ψ.ellipticSet B = ↑((ell1 q r).map loc.toEquiv.toEmbedding)) ∧
        (P.B.Presents P.x → Fintype.card E.index = 1 → InnerLifts ψ →
          Nat.card ψ.Components = 2 ∧ (∃! x, x ∈ ψ.ellipticSet B) ∧ HasBarredWeight D₀ ψ B h (1 / 8))) ∧
      (RankOneBlock B.group → InnerLifts ψ → neutral ψ.centralizer = ψ.centralizer →
        Subsingleton ψ.Components ∧ ψ.ellipticSet B = Set.univ ∧ HasBarredWeight D₀ ψ B h (-1 / 8))

end Langlands.Endoscopy.Tempered
