import Langlands.Endoscopy.Weighted.StableFactor
import Langlands.Endoscopy.Weighted.AmbientCharacter

/-! # Central shifts and the character in the absolute comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

variable {Γ S Y A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S] [MulDistribMulAction Γ S]
  [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y] {x : MulAction.fixedPoints Γ Y}
  [CommGroup A] [MulDistribMulAction Γ A]
  {U V H J X' : Type*} [CommGroup U] [CommGroup V] [Group H] [Group J]
  [MulDistribMulAction Γ H] [MulAction Γ X'] {C : TorusComplex Γ U V}
  {B' : TwistedSpace J X'} {π : H →* J}
  {d : LieOrbitFactor S x A} {T : PinnedTorus C B' π} {i : OrbitEmbedding d T}
  {Uₐ Vₐ G Gbar X I : Type*} [CommGroup Uₐ] [CommGroup Vₐ] [Group G] [Group Gbar]
  {Cₐ : TorusComplex Γ Uₐ Vₐ} {πₐ : H →* Gbar} {F : TorusAbelianization Cₐ G πₐ}
  {B : TwistedSpace G X} {z : I → Y} {e : I → G} {e₀ : G}

/-- Expansion of a family of rational points on geometric points. The
variable simply connected part belongs to one stable orbit. The common
right factor represents the exponential of the central shift. -/
structure OrbitExpansion (i : OrbitEmbedding d T) (F : TorusAbelianization Cₐ G πₐ)
    (z : I → Y) (e : I → G) (e₀ : G) where
  b : isotropy S x
  fixed : ∀ σ : Γ, σ • b.val = b.val
  shift : Gbar
  base : F.rat e₀ = πₐ (i.incl b.val) * shift
  point : ∀ k, ∃ g : Transporter S x, z k = g.val • x.val ∧
    F.rat (e k) = πₐ (i.incl (g.val * b.val * g.val⁻¹)) * shift

namespace OrbitExpansion
variable (m : OrbitExpansion i F z e e₀)

theorem fixed_conjugate (g : Transporter S x) (σ : Γ) :
    σ • (g.val * m.b.val * g.val⁻¹) = g.val * m.b.val * g.val⁻¹ := by
  let u := (transporterCocycle S x g).val σ
  have hc : u * m.b = m.b * u := d.e.injective (by rw [map_mul, map_mul, mul_comm])
  have hu : g.val⁻¹ * σ • g.val * m.b.val = m.b.val * (g.val⁻¹ * σ • g.val) :=
    congrArg Subtype.val hc
  rw [smul_mul', smul_mul', smul_inv', m.fixed]
  calc
    _ = g.val * (g.val⁻¹ * σ • g.val * m.b.val) * (σ • g.val)⁻¹ := by group
    _ = _ := by rw [hu]; group

include m in
theorem multiplier (k : I) : ∃ h : H, (∀ σ : Γ, σ • h = h) ∧ F.rat (e k * e₀⁻¹) = πₐ h := by
  obtain ⟨g, _, hg⟩ := m.point k
  refine ⟨i.incl ((g.val * m.b.val * g.val⁻¹) * m.b.val⁻¹), fun σ => ?_, ?_⟩
  · rw [← i.equivariant, smul_mul', smul_inv', m.fixed_conjugate, m.fixed]
  · rw [map_mul, map_inv, hg, m.base]
    simp only [map_mul, map_inv]
    group

include m in
theorem supported (k : I) : z k ∈ MulAction.orbit S x.val ∩ MulAction.fixedPoints Γ Y := by
  obtain ⟨g, h, _⟩ := m.point k
  rw [h]
  exact ⟨⟨_, rfl⟩, g.property⟩

/-- Agreement of the rational point with the transported pinning in the
geometric adjoint space, from the analogous agreement at the base point. -/
theorem pinning (c : T.Conjugation) (ad : Gbar →* J) (ha : ∀ h, ad (πₐ h) = π h)
    (p : X → X') (hp : ∀ a y, p (B.left a y) = B'.left (ad (F.rat a)) (p y))
    (η : X) (hc : ∀ s, π (i.incl s) ∈ B'.centralizer (B'.left (ad m.shift) (p η)))
    (hb : p (B.left e₀ η) = B'.left (T.ad T.ν) T.e) (k : I) :
    ∃ g : Transporter S x, z k = g.val • x.val ∧
      p (B.left (e k) η) = B'.left ((i.pinAt c g).ad (i.pinAt c g).ν) (i.pinAt c g).e := by
  obtain ⟨g, hz, hg⟩ := m.point k
  refine ⟨g, hz, ?_⟩
  let o := B'.left (ad m.shift) (p η)
  have ho : B'.ad o (π (i.incl g.val)) = π (i.incl g.val) :=
    (B'.mem_centralizer_iff_ad_eq _ _).mp (hc _)
  rw [i.pinAt_point, ← hb, hp, hp, hg, m.base, map_mul ad, map_mul ad, ha, ha,
    B'.mul_left, B'.mul_left]
  change B'.left _ o = B'.conj _ (B'.left _ o)
  rw [TwistedSpace.conj, B'.commute, B'.commute, B'.right_eq_left_ad, map_inv, ho, inv_inv]
  simp only [map_mul, map_inv, B'.mul_left]

variable {W U' V' L M G₁ X₁ : Type*} [Group W] [TopologicalSpace W] [CommGroup U'] [CommGroup V']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  [Group G₁] {B₁ : TwistedSpace G₁ X₁} {D : TorusComplex W U' V'} {ρ : L →* M}
  {R S₀ V₀ Y₀ : Type*} [Group R] [Group S₀] [MulAction R V₀] [MulAction R Y₀]
  {l : RationalLifts Γ S R} {j : R →* G}
  {Vᵣ Rbar : Type*} [CommGroup Vᵣ] [Group Rbar] [MulDistribMulAction Γ Rbar]
  {Cᵣ : TorusComplex Γ A Vᵣ} {N : AbelianLift d l Cᵣ Rbar}
  {Bₐ Nₐ Bᵣ Nᵣ : Type*} [CommGroup Bₐ] [CommGroup Nₐ] [CommGroup Bᵣ] [CommGroup Nᵣ]
  {Dₐ : TorusComplex W Bₐ Nₐ} {Dᵣ : TorusComplex W Bᵣ Nᵣ}
  {Pₐ : TorusComplex.Pairing Cₐ Dₐ} {Q : TorusComplex.Pairing Cᵣ Dᵣ}
  {P : TorusComplex.Pairing C D} {ω : G →* ℂˣ}

/-- Maps of the torus complexes and their duals for the three comparisons.
The endoscopic element and the ambient character parameter are in the same
ambient dual torus. -/
structure CharacterDiagram (i : OrbitEmbedding d T) (F : TorusAbelianization Cₐ G πₐ)
    (N : AbelianLift d l Cᵣ Rbar) (j : R →* G) (P : TorusComplex.Pairing C D)
    (Pₐ : TorusComplex.Pairing Cₐ Dₐ) (Q : TorusComplex.Pairing Cᵣ Dᵣ)
    (Z : WeilTorus D ρ) (ω : G →* ℂˣ) where
  inc : N.Inclusion F j i.incl
  q : Dₐ.Map Dᵣ
  ambient : TorusComplex.Natural inc.p q Q Pₐ
  lc : ∀ z, Cᵣ.regular z → IsLocallyConstant z
  r : V' →* Nᵣ
  eqv : ∀ w v, r (D.act₁ w v) = Dᵣ.act₁ w (r v)
  killed : ∀ u, r (D.d u) = 1
  regular : Dᵣ.regular 1
  twisted : TorusComplex.Natural (N.toTwisted i.j lc)
    (AbelianLift.fromTwisted D Dᵣ r eqv killed regular) Q P
  fixedDual : Subgroup Nᵣ
  fixed : ∀ u, (∀ w, Dᵣ.act₁ w u = u) → u ∈ fixedDual
  β : fixedDual →* LocallyConstantH1 Γ A →* ℂˣ
  lie : TorusComplex.Natural i.j.classMap (TorusComplex.projection D Dᵣ.act₁ r eqv killed)
    (ClassPairing.pairing fixed β) P
  α : W → Bₐ
  parameter : F.HasParameter ω Pₐ (α, 1)
  s : Bₐ
  θ : MulAut Bₐ
  projection : ∀ b, q.f₀ (θ b) = q.f₀ b
  t : W → Bₐ
  twist : W → Bₐ
  relation : ∀ w, s = α w * (t w * (θ (t w))⁻¹) * twist w
  weyl : ∀ w, q.f₀ (twist w) = Dᵣ.act₀ w (q.f₀ s)
  adjoint : Dᵣ.d (q.f₀ s) = r Z.s
  lie_character : ∀ a : fixedDual, a.val = r Z.s → d.χ = β a

namespace CharacterDiagram
variable {Z : WeilTorus D ρ} (b : CharacterDiagram i F N j P Pₐ Q Z ω)

include b in
theorem restriction : i.j.character P Z.cycle = d.χ := by
  have hs : b.r Z.s ∈ b.fixedDual := by
    apply b.fixed
    intro w
    have h := congrArg b.r (Z.coboundary w)
    rw [b.killed, map_mul, map_inv, b.eqv] at h
    exact (inv_mul_eq_one.mp h.symm).symm
  exact (ClassPairing.restrict b.fixed b.β i.j P b.r b.eqv b.killed b.lie Z.cycle
    ⟨b.r Z.s, hs⟩ rfl).trans (b.lie_character _ rfl).symm

include b in
theorem weight : l.weight d N.center = ω.comp j :=
  b.inc.weight_eq_restrict b.parameter b.q b.ambient P i.j b.lc b.r b.eqv b.killed b.regular
    b.twisted Z.cycle b.restriction b.θ b.projection b.s b.t b.twist b.adjoint b.relation b.weyl

end CharacterDiagram

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ k, Field (E k)] {Z : WeilTorus D ρ}

/-- The absolute coefficient for each point, with the common shift in its
exponential and the ambient character at the chosen refinement element. -/
theorem refinement (c : T.Conjugation) (b : CharacterDiagram i F N j P Pₐ Q Z ω)
    (r : ∀ k, RootFactor (E k)) (ν : ∀ k, E k) (hreg : ∀ k, (r k).Regular (ν k))
    (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B) (δ : X₁) (η : X)
    (hr : Cₐ.regular 1) {y : (W → Bₐ) × Nₐ} (hZ : F.HasParameter lamZ.χ Pₐ y)
    (f : Y₀ → Y) (ha : ∀ a y, f (a • y) = (l.lift a).val • f y)
    (π₀ : S₀ →* R) (pr : V₀ → Y₀) (X₀ : I → V₀)
    (m : OrbitExpansion i F (fun k => f (pr (X₀ k))) e e₀)
    (k : Σ a, SCOrbitIndex π₀ (X₀ a)) :
    i.coefficient c P Z r ν hreg lam₁ lamZ δ (B.left (e k.1) η) (f (pr (X₀ k.1))) *
        (ω (j (scOrbitTransporter π₀ (X₀ k.1) k.2)) : ℂ) =
      (OrbitEmbedding.scalar P Z r ν hreg lam₁ lamZ d T δ (B.left e₀ η) : ℂ) *
        d.factor (f (scOrbitPoint π₀ pr X₀ k)) := by
  obtain ⟨h, hf, he⟩ := m.multiplier k.1
  have hχ := F.trivial_on_sc hZ hr hf he
  have hh := i.coefficient_refinement c P Z r ν hreg lam₁ lamZ δ b.restriction (B.left e₀ η)
    l N.center (ω.comp j) b.weight f ha π₀ pr X₀ k _ hχ
  rw [← B.mul_left, inv_mul_cancel_right] at hh
  exact hh

end OrbitExpansion
end Langlands.Endoscopy.Weighted
