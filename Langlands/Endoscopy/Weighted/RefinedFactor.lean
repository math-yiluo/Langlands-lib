import Langlands.Endoscopy.Weighted.ClassFactorProof

/-! # One transfer calculation for all faces of a surviving twist -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified

open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor SimultaneousTransfer

universe u v w t e l s a b i j k z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s}
  {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular}
  {Λ : Type z} {D : SurvivingClasses P j ι} {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}

/-- Conjugation transports the neutral subgroup in the diagram convention.
Only points on a matching row enter the condition. -/
def LeviMatching.NeutralConjugacy {A B : Tests.{u,v}} {R : Ordinary A} {M : Subgroup R.G}
    (L : LeviMatching R M B) : Prop :=
  ∀ (k : L.Diagram) (δ : L.X') (γ : L.X), L.U.diagram k δ γ → ∀ g : M,
    L.U.neutral (L.P.ad (L.P.conj g γ)) =
      (L.U.neutral (L.P.ad γ)).map (MulAut.conj g⁻¹).toMonoidHom

namespace SurvivingClasses

variable (D : SurvivingClasses P j ι) (q : Σ y, ι y)

/-- The original diagram gives a nonzero value, which remains nonzero upon
conjugation and so gives a diagram at the moved point. -/
theorem diagram_source : ∃ k, P.L.U.diagram k (P.L.q j.val) (D.source q) := by
  obtain ⟨_, _, k, hk, _⟩ := (P.diagrams j).2 (D.label q)
  have h := (P.L.U.value_ne_zero_iff _ _).mpr ⟨k, hk⟩
  apply (P.L.U.value_ne_zero_iff _ _).mp
  rw [source, P.L.U.conjugate]
  exact mul_ne_zero (Units.ne_zero _) h

/-- The two computations of the moved neutral subgroup agree, since
the Levi inclusion intertwines the two conjugations. -/
theorem neutral_source (h : P.L.NeutralConjugacy) : D.Neutral q := by
  obtain ⟨_, hs, k, hk, _⟩ := (P.diagrams j).2 (D.label q)
  rw [Neutral, source, h k _ _ hk, ← D.connected, hs, Subgroup.map_map, Subgroup.map_map]
  rfl

end SurvivingClasses

namespace ClassDescent

variable (C : ClassDescent D W) (y : Fin n)
variable {Γ S Y A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S] [MulDistribMulAction Γ S]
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
      (r : ∀ k, RootFactor (E k)) (ν : ∀ k, E k) (hreg : ∀ k, (r k).Regular (ν k))

/-- Read the adjoint part of a diagram from the root factors and the inverse
pairing at a pinning representing its geometric point. -/
def ReadsPinned (p : P.L.X → X') : Prop :=
  ∀ (k : P.L.Diagram) (γ : P.L.X), P.L.U.diagram k (P.L.q j.val) γ →
    ∀ g : Transporter S x, p γ = B'.left ((i.pinAt c g).ad (i.pinAt c g).ν) (i.pinAt c g).e →
      P.L.U.adjointFactor k (P.L.P.ad γ) =
        mwRootUnit r ν hreg * (P₀.pair (i.pinAt c g).representative Z.representative)⁻¹

include _b in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- The comparison on the common simply connected Levi gives the refined
factor identity on every face. The factor and multiplier are taken at the
same base pinning throughout. -/
theorem factors_at (hω : C.ω.comp P.M.subtype = P.L.ω) (hn : P.L.NeutralConjugacy)
    (o : P.L.X) (o' : P.L.X') (ho : P.L.U.source.lift o = 1) (ho' : P.L.U.target.lift o' = 1)
    (hr : Kₐ.regular 1) (z₀ : (W' → Bₐ) × Nₐ) (hZ : Ab.HasParameter P.L.U.source.char Pₐ z₀)
    (f : (C.A y).W → Y) (hf : ∀ a v, f (a • v) = (l.lift a).val • f v)
    (hrow : ∀ L k, (W L).factor (C.classes y L k) =
      d.factor (f (scOrbitPoint (C.A y).π (C.A y).pr (C.A y).X k)))
    (η : P.L.X) (e : ι y → P.M) (e₀ : P.M)
    (he : ∀ q, P.L.incl (P.L.P.left (e q) η) = D.ϕ ⟨y,q⟩)
    (m : OrbitExpansion i Ab (fun q => f ((C.A y).pr ((C.A y).X q))) e e₀)
    (ad : Gbar →* J) (ha : ∀ h, ad (πₐ h) = π h)
    (p : P.L.X → X') (hp : ∀ a z, p (P.L.P.left a z) = B'.left (ad (Ab.rat a)) (p z))
    (hc : ∀ s, π (i.incl s) ∈ B'.centralizer (B'.left (ad m.shift) (p η)))
    (hb : p (P.L.P.left e₀ η) = B'.left (T.ad T.ν) T.e)
    (hpin : ReadsPinned (P := P) (j := j) d T i P₀ Z c r ν hreg p)
    (hκ : C.κ y = OrbitEmbedding.scalar P₀ Z r ν hreg (P.L.U.target.extension o')
      (P.L.U.source.extension o) d T (P.L.q j.val) (P.L.P.left e₀ η)) :
    ∀ q a L, C.factor ⟨y,q⟩ * (C.ω ((C.A y).transporter q a) : ℂ) =
      (C.κ y : ℂ) * (W L).factor (C.classes y L ⟨q,a⟩) := by
  intro q a L
  let F₀ := Function.extend (C.embed y L) f (fun _ => x.val)
  have hF (v : (C.A y).W) : F₀ (C.embed y L v) = f v :=
    (C.embed y L).injective.extend_apply _ _ _
  refine classFactor C y L hω (fun z => D.neutral_source ⟨y,z⟩ hn) o o' ho ho'
    d T i Ab N Pₐ Q P₀ Z c _b r ν hreg hr z₀ hZ F₀ ?_ ?_ η e e₀ he ?_ ?_ hκ q a
  · intro b v
    rw [hF, hF, hf]
  · intro u
    obtain ⟨k, rfl⟩ := (C.classes y L).surjective u
    rw [C.points, hF, hrow]
  · simp only [hF]
    exact m
  · intro z
    obtain ⟨k, hk⟩ := D.diagram_source ⟨y,z⟩
    obtain ⟨g, hg, hpg⟩ := m.pinning c ad ha p hp η hc hb z
    have hz : P.L.P.left (e z) η = D.source ⟨y,z⟩ :=
      P.L.injective ((he z).trans (D.incl_source _).symm)
    rw [hz] at hpg
    exact ⟨k, hk, g, (hF _).trans hg, hpin k _ hk g hpg⟩

end ClassDescent
end Langlands.Endoscopy.Weighted.Unramified
