import Langlands.Stabilization.Descent.DescentStableXi
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof

/-! # Stable transport of the component index -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients TwistedElliptic DescentRationalXi
open TwistedElliptic.Centralizer TwistedElliptic.StableIndexCount
open Endoscopy

namespace DescentStableXi

section Cosets

variable {Γ A B : Type} [Group A] [Group B] [SMul Γ A] [SMul Γ B]

private abbrev Fixed (Γ : Type) [SMul Γ A] (N : Subgroup A) :=
  {c : A ⧸ N // ∀ y : A, QuotientGroup.mk y = c → ∀ σ : Γ, QuotientGroup.mk (σ • y) = c}

/-- A group isomorphism that matches the two subgroups and commutes with the
actions modulo the target subgroup restricts to a bijection of fixed cosets. -/
private theorem fixedEquiv (N : Subgroup A) (M : Subgroup B) (e : A ≃* B)
    (hn : ∀ y, y ∈ N ↔ e y ∈ M)
    (hg : ∀ (y : A) (σ : Γ), (e (σ • y))⁻¹ * (σ • e y) ∈ M) :
    ∃ f : Fixed Γ N ≃ Fixed Γ M, ∀ c, ∀ y : A, QuotientGroup.mk y = c.val →
      QuotientGroup.mk (e y) = (f c).val := by
  let E : A ⧸ N ≃ B ⧸ M := Quotient.congr e.toEquiv (by
    intro y z
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    simpa using hn (y⁻¹ * z))
  have hm (y : A) : E (QuotientGroup.mk y) = QuotientGroup.mk (e y) := rfl
  have hs (y : A) (σ : Γ) : E (QuotientGroup.mk (σ • y)) = QuotientGroup.mk (σ • e y) :=
    QuotientGroup.eq.mpr (hg y σ)
  have he (c : A ⧸ N) : (∀ y : A, QuotientGroup.mk y = c → ∀ σ : Γ, QuotientGroup.mk (σ • y) = c) ↔
      ∀ z : B, QuotientGroup.mk z = E c → ∀ σ : Γ, QuotientGroup.mk (σ • z) = E c := by
    constructor
    · intro h z hz σ
      obtain ⟨y, rfl⟩ := e.surjective z
      rw [← hm, E.injective.eq_iff] at hz
      rw [← hs, h y hz σ]
    · intro h y hy σ
      apply E.injective
      rw [hs]
      exact h _ ((hm _).symm.trans (congrArg E hy)) σ
  exact ⟨E.subtypeEquiv he, fun _ y hy => (hm y).symm.trans (congrArg E hy)⟩

end Cosets

variable {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) {θ : G ≅ G} {p q : rationalPoints G} {x : Geom G}

local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F))
  (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))
local notation "Z" => (fun r => SubgroupFunctor.ClosedRepresentative.group (full hG θ r))
local notation "ι" => (fun r => GaloisH1.onPoints (SubgroupFunctor.ClosedRepresentative.hom (full hG θ r)))
local notation "N" => (fun r => MonoidHom.range (GaloisH1.onPoints (identityComponentι (Z r))))

/-- Conjugation on the full centralizer, in its own geometric points. -/
private theorem full_equiv (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x) :
    ∃ e : Geom (Z q) ≃* Geom (Z p), ∀ y, ι p (e y) = x * ι q y * x⁻¹ := by
  have hr (y : Geom (Z q)) : ∃ z : Geom (Z p), ι p z = x * ι q y * x⁻¹ :=
    (geomFull_transport hG hx hs _).mp ⟨y, rfl⟩
  choose f hf using hr
  have hi : Function.Injective f := by
    intro y z h
    have e := congrArg (ι p) h
    rw [hf, hf, mul_right_cancel_iff, mul_left_cancel_iff] at e
    exact full_injective hG θ q e
  have hu : Function.Surjective f := by
    intro z
    have he : x * (x⁻¹ * ι p z * x) * x⁻¹ = ι p z := by group
    obtain ⟨y, hy⟩ := (mem_geomFull_range hG θ q _).mp
      ((geomFull_transport hG hx hs _).mpr (by rw [he]; exact ⟨z, rfl⟩))
    refine ⟨y, full_injective hG θ p ?_⟩
    rw [hf, hy, he]
  refine ⟨{ Equiv.ofBijective f ⟨hi, hu⟩ with map_mul' := ?_ }, hf⟩
  intro y z
  change f (y * z) = f y * f z
  apply full_injective hG θ p
  rw [hf, map_mul, map_mul, hf, hf]
  group

-- Use the connected family argument of StableConjugacyProof over the geometric point.
local notation "B" => Spec (CommRingCat.of F)

omit [CharZero F] in
private theorem neutral_lift {H : GroupScheme B} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    {V : Over B} [ConnectedSpace V.left] (y : V ⟶ H.X) (e : Ω ⟶ V) (he : e ≫ y = 1) :
    ∃ d : V ⟶ (identityComponent H).X, d ≫ (identityComponentι H).hom.hom = y := by
  have hr : Set.range y.left ⊆ Set.range (identityComponentι H).hom.hom.left := by
    rw [IdentityComponent.range_identityComponentι]
    apply (isConnected_range y.left.continuous).isPreconnected.subset_connectedComponent
    let a : (Ω).left := IsLocalRing.closedPoint (AlgebraicClosure F)
    refine ⟨e.left a, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, he, CategoryTheory.Hom.one_def,
      Over.comp_left, Scheme.Hom.comp_apply, IdentityComponent.unit_left_apply]
  exact ⟨FiniteEtaleImage.liftOver _ y hr, FiniteEtaleImage.liftOver_fac _ _ _⟩

private theorem neutral_transport (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x)
    {U : Over B} (s : U ⟶ Ω) (d : U ⟶ (identityComponent (full hG θ q).group).X) :
    ∃ b : U ⟶ (identityComponent (full hG θ p).group).X,
      b ≫ (identityComponentι (full hG θ p).group ≫ (full hG θ p).hom).hom.hom =
        (s ≫ x) * (d ≫ (identityComponentι (full hG θ q).group ≫ (full hG θ q).hom).hom.hom) *
          (s ≫ x)⁻¹ := by
  let D := identityComponent (full hG θ q).group
  let i := identityComponentι (full hG θ q).group
  let j := (full hG θ q).hom
  -- Conjugate the universal point of the neutral component over the algebraic closure.
  let V := Ω ⊗ D.X
  let a : V ⟶ Ω := fst _ _
  let r : V ⟶ D.X := snd _ _
  have hV : ConnectedSpace V.left := by
    change ConnectedSpace ↥(Limits.pullback (Ω).hom D.X.hom : Scheme.{0})
    have : ConnectedSpace (Ω).left := inferInstanceAs (ConnectedSpace (PrimeSpectrum (AlgebraicClosure F)))
    infer_instance
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp
    (((((stableConjugacy hG θ).2 p).2 q x hx hs).2.1 V a (r ≫ (i ≫ j).hom.hom)).mp
      (SubgroupFunctor.mem_range.mpr ⟨r ≫ i.hom.hom, by rw [Category.assoc, Grp.comp_hom_hom]⟩))
  let e : Ω ⟶ V := lift (𝟙 _) 1
  have he : e ≫ y = 1 := by
    apply (full hG θ p).represents.1.right_cancellation
    rw [Category.assoc, hy, MonObj.one_comp, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
      ← Category.assoc e r, show e ≫ r = 1 from lift_snd _ _, MonObj.one_comp, mul_one,
      mul_inv_cancel]
  obtain ⟨z, hz⟩ := neutral_lift y e he
  refine ⟨lift s d ≫ z, ?_⟩
  rw [Grp.comp_hom_hom, Category.assoc, ← Category.assoc z, hz, hy, MonObj.comp_mul,
    MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc _ a, ← Category.assoc _ r]
  rw [show lift s d ≫ a = s from lift_fst _ _, show lift s d ≫ r = d from lift_snd _ _]

private theorem neutral_forward (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x) {y : Geom (Z q)} {z : Geom (Z p)}
    (hz : ι p z = x * ι q y * x⁻¹) (hy : y ∈ N q) : z ∈ N p := by
  obtain ⟨d, rfl⟩ := hy
  obtain ⟨b, hb⟩ := neutral_transport hG hx hs (𝟙 _) d
  rw [Category.id_comp] at hb
  refine ⟨b, full_injective hG θ p ?_⟩
  rw [hz, ← onPoints_comp, ← onPoints_comp]
  exact hb

private theorem neutral_iff (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x) {y : Geom (Z q)} {z : Geom (Z p)}
    (hz : ι p z = x * ι q y * x⁻¹) : y ∈ N q ↔ z ∈ N p := by
  refine ⟨neutral_forward hG hx hs hz, neutral_forward hG (reverse_endpoint hx)
    (reverse_transporter hG hx hs) ?_⟩
  rw [hz]
  group

/-- Conjugation by a point of the stable centralizer acts trivially on components. -/
private theorem trivial_action {a : Geom G} (ha : a ∈ geomStable hG θ p)
    {u v : Geom (Z p)} (he : ι p u = a * ι p v * a⁻¹) : u⁻¹ * v ∈ N p := by
  obtain ⟨z, hz, d, hd, hzd⟩ := ((stableCentralizer hG θ p).2.2.2.2.1
    (AlgebraicClosure F) a).mp ha
  obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp hd
  let t := GaloisH1.onPoints (identityComponentι (Z p)) b
  have ht : t ∈ N p := ⟨b, rfl⟩
  have h : z * ι p t = a := by
    change z * ι p (GaloisH1.onPoints _ b) = a
    rw [← onPoints_comp]
    exact hzd
  have hu : u = t * v * t⁻¹ := by
    apply full_injective hG θ p
    rw [he, ← h, map_mul, map_mul, map_inv, mul_inv_rev, mul_assoc z, ← mul_assoc _ _ z⁻¹,
      mul_assoc z, (commute_of_mem_center hz.1 _).eq, mul_inv_cancel_right]
  have hn : (N p).Normal := ⟨fun n hn g =>
    IdentityComponent.isNormal_range_identityComponentι (Z p) _ g n (Subgroup.mem_top g) hn⟩
  rw [hu, show (t * v * t⁻¹)⁻¹ * v = t * (v⁻¹ * t⁻¹ * (v⁻¹)⁻¹) by group]
  exact (N p).mul_mem ht (hn.conj_mem _ ((N p).inv_mem ht) _)

private theorem galois_difference (hx : endpoint θ p x = geometricPoint q)
    (hs : IsStableTransporter hG θ p x) (e : Geom (Z q) ≃* Geom (Z p))
    (he : ∀ y, ι p (e y) = x * ι q y * x⁻¹) (y : Geom (Z q)) (σ : Gal F) :
    (e (σ • y))⁻¹ * (σ • e y) ∈ N p := by
  apply trivial_action hG (hs σ)
  rw [he, GaloisH1.onPoints_smul, GaloisH1.onPoints_smul, he]
  exact (((stableConjugacy hG θ).2 p).2 q x hx hs).2.2 σ (ι q y)

end DescentStableXi

open DescentStableXi

/-- Stable transport of the fixed components and the resulting arithmetic product. -/
theorem descentStableXi : DescentStableXiStatement := by
  have transport : ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
      (a b : A.Point) (x : Geom A.G),
      endpoint A.X.twist a.val x = geometricPoint b.val →
      IsStableTransporter A.X.group.reductive A.X.twist a.val x →
      ∃ e : Input.FixedXi (A := A) b ≃ Input.FixedXi (A := A) a,
        ∀ c, ∀ y : Geom (Input.fullGroup (A := A) b), QuotientGroup.mk y = c.val →
          ∃ z : Geom (Input.fullGroup (A := A) a),
            into (A := A) a z = x * into (A := A) b y * x⁻¹ ∧ QuotientGroup.mk z = (e c).val := by
    intro F _ _ V A a b x hx hs
    obtain ⟨e, he⟩ := full_equiv A.X.group.reductive hx hs
    obtain ⟨f, hf⟩ := fixedEquiv _ _ e
      (fun y => neutral_iff A.X.group.reductive hx hs (he y))
      (galois_difference A.X.group.reductive hx hs e he)
    exact ⟨f, fun c y hy => ⟨e y, he y, hf c y hy⟩⟩
  refine ⟨transport, ?_⟩
  intro hcount F _ _ V A P a b h
  have hab : A.X.space.orbit a = A.X.space.orbit b := congrArg Subtype.val (P.chi.injective h)
  have hb : b ∈ A.X.space.orbit a := by
    rw [hab]
    exact (stableConjugacy A.X.group.reductive A.X.twist).1.refl b.val
  obtain ⟨x, hx, hs⟩ := hb
  obtain ⟨e, -⟩ := transport (A := A) a b x hx hs
  have hc := Nat.card_congr e.symm
  exact ⟨hc, (hcount (A := A) a).2.1.symm.trans (hc.trans (hcount (A := A) b).2.1)⟩

end Langlands.Stabilization.Descent
