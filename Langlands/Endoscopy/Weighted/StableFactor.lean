import Langlands.Endoscopy.Weighted.TransportedPinning
import Langlands.Endoscopy.Weighted.OrbitComparison

/-! # Absolute coefficients along a stable Lie orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.OrbitEmbedding
open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

variable {Γ S Y A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S] [MulDistribMulAction Γ S]
  [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y] {x : MulAction.fixedPoints Γ Y}
  [CommGroup A] [MulDistribMulAction Γ A]
  {U V H J X' : Type*} [CommGroup U] [CommGroup V] [Group H] [Group J]
  [MulDistribMulAction Γ H] [MulAction Γ X'] {C : TorusComplex Γ U V}
  {B' : TwistedSpace J X'} {π : H →* J}
  {d : LieOrbitFactor S x A} {T : PinnedTorus C B' π} (i : OrbitEmbedding d T)
  (c : T.Conjugation)

/-- The pinning at a rational point of the stable orbit, using a geometric
transporter from the base point. -/
def pinAt (g : Transporter S x) : PinnedTorus C B' π :=
  PinnedTorus.conjugate c (i.incl g.val) (i.j.incl ∘ (cocycle d g).val)
    (i.j.regular _ (locallyConstant d g)) (i.embedded g) (fun _ => i.j.killed _)

theorem pinAt_transport (g : Transporter S x) : T.Transport (i.pinAt c g) (i.incl g.val) :=
  PinnedTorus.transport_conjugate c _ _ _ (i.embedded g) (fun _ => i.j.killed _)

theorem pinAt_point (g : Transporter S x) :
    B'.left ((i.pinAt c g).ad (i.pinAt c g).ν) (i.pinAt c g).e =
      B'.conj (π (i.incl g.val))⁻¹ (B'.left (T.ad T.ν) T.e) :=
  PinnedTorus.point_conjugate c _ _ _ (i.embedded g) (fun _ => i.j.killed _)

variable {W U' V' L M G X G₁ X₁ : Type*} [Group W] [CommGroup U'] [CommGroup V']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  [Group G] [Group G₁] {B : TwistedSpace G X} {B₁ : TwistedSpace G₁ X₁}
  {D : TorusComplex W U' V'} {ρ : L →* M}
  {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ k, Field (E k)]
  (P : TorusComplex.Pairing C D) (Z : WeilTorus D ρ)
  (r : ∀ k, RootFactor (E k)) (ν : ∀ k, E k) (hreg : ∀ k, (r k).Regular (ν k))
  (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B) (δ : X₁)

private def transporter (y : RationalPoint S x) : Transporter S x :=
  ⟨y.property.1.choose, by
    have h : y.property.1.choose • x.val = y.val := y.property.1.choose_spec
    rw [h]
    exact y.property.2⟩

/-- Absolute group coefficient on a single matching stable class. The Lie
coordinate selects the pinning, while the twisted point supplies the
extended character value. The function is zero off the rational locus. -/
def coefficient (γ : X) (y : Y) : ℂ := by
  classical
  exact if hy : y ∈ MulAction.orbit S x.val ∩ MulAction.fixedPoints Γ Y then
    (mwAbsoluteAt P (i.pinAt c (transporter (⟨y, hy⟩ : RationalPoint S x))) Z r ν hreg
      lam₁ lamZ δ γ : ℂ) else 0

theorem coefficient_ne_zero (γ : X) (y : Y) :
    i.coefficient c P Z r ν hreg lam₁ lamZ δ γ y ≠ 0 ↔
      y ∈ MulAction.orbit S x.val ∩ MulAction.fixedPoints Γ Y := by
  unfold coefficient
  split <;> simp_all

theorem coefficient_eq (hc : i.j.character P Z.cycle = d.χ) (γ : X) (y : Y)
    (u : G) (hu : lamZ.χ u = 1) :
    i.coefficient c P Z r ν hreg lam₁ lamZ δ (B.left u γ) y =
      (scalar P Z r ν hreg lam₁ lamZ d T δ γ : ℂ) * d.factor y := by
  classical
  unfold coefficient
  split
  · rename_i hy
    let g := transporter (⟨y, hy⟩ : RationalPoint S x)
    have he := d.factor_smul g
    rw [show g.val • x.val = y from hy.1.choose_spec] at he
    rw [he]
    exact congrArg Units.val (i.compare P Z r ν hreg lam₁ lamZ hc δ γ g (i.pinAt_transport c g) u hu)
  · rename_i hy
    rw [not_ne_iff.mp (mt d.factor_ne_zero.mp hy), mul_zero]

theorem coefficient_smul (hc : i.j.character P Z.cycle = d.χ) (γ : X) (g : Transporter S x) :
    i.coefficient c P Z r ν hreg lam₁ lamZ δ γ (g.val • x.val) =
      (mwAbsoluteAt P (i.pinAt c g) Z r ν hreg lam₁ lamZ δ γ : ℂ) := by
  have h := i.coefficient_eq c P Z r ν hreg lam₁ lamZ δ hc γ (g.val • x.val) 1 (map_one _)
  have he := i.compare P Z r ν hreg lam₁ lamZ hc δ γ g (i.pinAt_transport c g) 1 (map_one _)
  rw [B.one_left, d.factor_smul] at h
  rw [B.one_left] at he
  rw [h, he, Units.val_mul]

variable {R S₀ V₀ Y₀ I : Type*} [Group R] [Group S₀] [MulAction R V₀] [MulAction R Y₀]

/-- The scalar is independent of the rational element and the refinement
index. Both sides vanish for points outside the rational stable orbit. -/
theorem coefficient_refinement (hc : i.j.character P Z.cycle = d.χ)
    (γ : X) (l : RationalLifts Γ S R) (hz : Subgroup.center S ≤ isotropy S x)
    (ω : R →* ℂˣ) (hω : l.weight d hz = ω)
    (f : Y₀ → Y) (ha : ∀ a y, f (a • y) = (l.lift a).val • f y)
    (π₀ : S₀ →* R) (pr : V₀ → Y₀) (X₀ : I → V₀) (k : Σ j, SCOrbitIndex π₀ (X₀ j))
    (u : G) (hu : lamZ.χ u = 1) :
    i.coefficient c P Z r ν hreg lam₁ lamZ δ (B.left u γ) (f (pr (X₀ k.1))) *
        (ω (scOrbitTransporter π₀ (X₀ k.1) k.2) : ℂ) =
      (scalar P Z r ν hreg lam₁ lamZ d T δ γ : ℂ) * d.factor (f (scOrbitPoint π₀ pr X₀ k)) := by
  classical
  rw [← hω, coefficient]
  split
  · rename_i hy
    let y : RationalPoint S x := ⟨_, hy⟩
    exact i.compare_refinement P Z r ν hreg lam₁ lamZ hc δ γ l hz f ha π₀ pr X₀ k
      (transporter y) y.property.1.choose_spec.symm (i.pinAt_transport c _) u hu
  · rename_i hy
    rw [scOrbitPoint, l.factor_inverse d hz f ha, not_ne_iff.mp (mt d.factor_ne_zero.mp hy),
      mul_zero, mul_zero, zero_mul]

end Langlands.Endoscopy.Weighted.OrbitEmbedding
