import Langlands.Endoscopy.Weighted.ClassDescent
import Langlands.Endoscopy.Weighted.InducedRegularProof
import Langlands.Endoscopy.Weighted.OrbitExpansion

/-! # Absolute coefficients at the descended Levi representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

namespace UnramifiedLift

variable {G X : Type*} [Group G] [TopologicalSpace G] {B : TwistedSpace G X}
  (U : UnramifiedLift B)

/-- Put the prescribed origin into the extension used in the absolute product. -/
def extension (o : X) : ExtensionData B := ⟨U.K, o, U.char, U.trivial⟩

theorem lift_eq {o : X} (ho : U.lift o = 1) (x : X) :
    U.lift x = (U.extension o).value x := by
  obtain ⟨a, rfl⟩ := B.left_bijective o |>.surjective x
  rw [U.left, ho, mul_one]
  exact ((U.extension o).value_chart a).symm

end UnramifiedLift

namespace Unramified

universe u v w t e l s a b i j k z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s}
  {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular}
  {Λ : Type z} {D : SurvivingClasses P j ι} {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}

namespace SurvivingClasses

variable (D : SurvivingClasses P j ι)

/-- The conjugate in the twisted Levi before inclusion into the ambient space. -/
def source (q : Σ y, ι y) : P.L.X :=
  P.L.P.conj ⟨D.g q, D.mem q⟩ (P.L.p (P.index j (D.label q)))

theorem incl_source (q : Σ y, ι y) : P.L.incl (D.source q) = D.ϕ q := by
  rw [source, P.L.conj, ← ((P.diagrams j).2 (D.label q)).1]
  exact D.move q

/-- Compatibility of the connected subgroup in a diagram with the
connected subgroup in the descent family. -/
def Neutral (q : Σ y, ι y) : Prop :=
  (P.L.U.neutral (P.L.P.ad (D.source q))).map P.M.subtype =
    P.R.space.centralizer (D.ϕ q) ⊓ D.N q.1

theorem relIndex_source {q : Σ y, ι y} (hn : D.Neutral q) :
    (P.L.U.neutral (P.L.P.ad (D.source q))).relIndex (P.L.P.centralizer (D.source q)) =
      D.index q := by
  rw [← P.L.relIndex_map_neutral, D.incl_source, hn, inf_comm P.M]
  rfl

end SurvivingClasses

namespace ClassDescent

variable (C : ClassDescent D W)

/-- Restrict the inclusion to the Levi on which the twisted diagram lives. -/
def intoLevi (y : Fin n) : (C.A y).R →* P.M :=
  (C.A y).incl.codRestrict P.M (fun r => C.levi y ⟨r, rfl⟩)

/-- Moving a row by right conjugation leaves the determinant and component
factors in the formula and puts the character into the numerator. -/
theorem moved_value (hω : C.ω.comp P.M.subtype = P.L.ω) (q : Σ y, ι y) :
    P.L.U.value (P.L.q j.val) (D.source q) =
      (P.L.U.scale : ℂ) * C.factor q / (D.index q : ℂ) := by
  let r := D.label q
  have hle := (componentIndex P.A P.R _ P.M P.split ((P.sums j).connected r)
    (P.abelian j r) (P.contains j r) P.levi.ge).1
  obtain ⟨hδ, hS, d, hd, hΔ⟩ := (P.diagrams j).2 r
  have hidx : D.index q = (P.L.U.neutral (P.L.P.ad (P.L.p (P.index j r)))).relIndex
      (P.L.P.centralizer (P.L.p (P.index j r))) := by
    rw [D.index_eq]
    change ((P.sums j).connected r).relIndex (P.R.space.centralizer ((P.sums j).δ r)) = _
    rw [← P.L.relIndex_map_neutral, ← hδ, inf_eq_right.mpr hle, hS]
  unfold SurvivingClasses.source factor
  rw [P.L.U.conjugate, ← DFunLike.congr_fun hω ⟨D.g q, D.mem q⟩,
    P.L.U.formula d _ _ hd, hidx,
    show (P.sums j).factor (D.label q) = _ from hΔ]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, div_eq_mul_inv]
  ring

/-- Remove the common scale and component divisor, retaining the two
normalized extensions and the adjoint factor. -/
theorem moved_factor (hω : C.ω.comp P.M.subtype = P.L.ω) {q : Σ y, ι y}
    (hn : D.Neutral q) (d : P.L.Diagram) (hd : P.L.U.diagram d (P.L.q j.val) (D.source q)) :
    C.factor q = (P.L.U.adjointFactor d (P.L.P.ad (D.source q)) : ℂ) *
      (P.L.U.source.lift (D.source q) : ℂ) / (P.L.U.target.lift (P.L.q j.val) : ℂ) := by
  have h := C.moved_value hω q
  rw [P.L.U.formula d _ _ hd, D.relIndex_source hn, div_eq_mul_inv] at h
  have hi : (D.index q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (D.index_ne q)
  have hs : (P.L.U.scale : ℂ) ≠ 0 := P.L.U.scale.ne_zero
  apply mul_left_cancel₀ hs
  apply mul_right_cancel₀ (inv_ne_zero hi)
  rw [← div_eq_mul_inv, ← h]
  ring

end ClassDescent

/-- Factor comparison for one surviving twist and one summand of the
weight decomposition. The root product and the inverse pairing are read
at the transported pinning. The common scalar is evaluated at the base. -/
def ClassFactorStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s}
    {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular}
    {Λ : Type z} {D : SurvivingClasses P j ι} {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}
    (C : ClassDescent D W) (y : Fin n) (L : Λ),
    C.ω.comp P.M.subtype = P.L.ω → (∀ q : ι y, D.Neutral ⟨y,q⟩) →
    ∀ (o : P.L.X) (o' : P.L.X'), P.L.U.source.lift o = 1 → P.L.U.target.lift o' = 1 →
    ∀ {Γ S Y A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S] [MulDistribMulAction Γ S]
      [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y] {x : MulAction.fixedPoints Γ Y}
      [CommGroup A] [MulDistribMulAction Γ A]
      {U V H J X' : Type*} [CommGroup U] [CommGroup V] [Group H] [Group J]
      [MulDistribMulAction Γ H] [MulAction Γ X'] {K : TorusComplex Γ U V}
      {B' : TwistedSpace J X'} {π : H →* J}
      (d : LieOrbitFactor S x A) (T : PinnedTorus K B' π) (i : OrbitEmbedding d T)
      {Uₐ Vₐ Gbar : Type*} [CommGroup Uₐ] [CommGroup Vₐ] [Group Gbar]
      {Kₐ : TorusComplex Γ Uₐ Vₐ} {πₐ : H →* Gbar} (Ab : TorusAbelianization Kₐ P.M πₐ)
      {W' U' V' L' M' : Type*} [Group W'] [TopologicalSpace W'] [CommGroup U'] [CommGroup V']
      [Group L'] [Group M'] [MulDistribMulAction W' L'] [MulDistribMulAction W' M']
      {D' : TorusComplex W' U' V'} {ρ : L' →* M'}
      {l : RationalLifts Γ S (C.A y).R}
      {Vᵣ Rbar : Type*} [CommGroup Vᵣ] [Group Rbar] [MulDistribMulAction Γ Rbar]
      {Kᵣ : TorusComplex Γ A Vᵣ} (N : AbelianLift d l Kᵣ Rbar)
      {Bₐ Nₐ Bᵣ Nᵣ : Type*} [CommGroup Bₐ] [CommGroup Nₐ] [CommGroup Bᵣ] [CommGroup Nᵣ]
      {Dₐ : TorusComplex W' Bₐ Nₐ} {Dᵣ : TorusComplex W' Bᵣ Nᵣ}
      (Pₐ : TorusComplex.Pairing Kₐ Dₐ) (Q : TorusComplex.Pairing Kᵣ Dᵣ)
      (P₀ : TorusComplex.Pairing K D') (Z : WeilTorus D' ρ) (c : T.Conjugation)
      (_b : OrbitExpansion.CharacterDiagram i Ab N (C.intoLevi y) P₀ Pₐ Q Z P.L.ω)
      {I : Type*} [Fintype I] {E : I → Type*} [∀ k, Field (E k)]
      (r : ∀ k, RootFactor (E k)) (ν : ∀ k, E k) (hreg : ∀ k, (r k).Regular (ν k)),
    Kₐ.regular 1 → ∀ (z₀ : (W' → Bₐ) × Nₐ), Ab.HasParameter P.L.U.source.char Pₐ z₀ →
    ∀ (f : (W L).D.L → Y),
    (∀ a v, f (C.embed y L (a • v)) = (l.lift a).val • f (C.embed y L v)) →
    (∀ q, (W L).factor q = d.factor (f ((W L).D.point q))) →
    ∀ (η : P.L.X) (e : ι y → P.M) (e₀ : P.M),
    (∀ q, P.L.incl (P.L.P.left (e q) η) = D.ϕ ⟨y,q⟩) →
    OrbitExpansion i Ab (fun q => f (C.embed y L ((C.A y).pr ((C.A y).X q)))) e e₀ →
    (∀ q : ι y, ∃ k, P.L.U.diagram k (P.L.q j.val) (D.source ⟨y,q⟩) ∧
      ∃ g : Transporter S x, f (C.embed y L ((C.A y).pr ((C.A y).X q))) = g.val • x.val ∧
        P.L.U.adjointFactor k (P.L.P.ad (D.source ⟨y,q⟩)) =
          mwRootUnit r ν hreg * (P₀.pair (i.pinAt c g).representative Z.representative)⁻¹) →
    C.κ y = OrbitEmbedding.scalar P₀ Z r ν hreg (P.L.U.target.extension o')
      (P.L.U.source.extension o) d T (P.L.q j.val) (P.L.P.left e₀ η) →
    ∀ (q : ι y) (a : (C.A y).orbit q),
      C.factor ⟨y,q⟩ * (C.ω ((C.A y).transporter q a) : ℂ) =
        (C.κ y : ℂ) * (W L).factor (C.classes y L ⟨q,a⟩)

end Unramified
end Langlands.Endoscopy.Weighted
