import Langlands.Stabilization.Descent.DescentRationalXi
import Langlands.Stabilization.TwistedElliptic.StableIndexCount

/-! # Counting fixed components by their connecting classes -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients TwistedElliptic
open TwistedElliptic.StableIndexCount

namespace DescentRationalXi

variable {F : Type} [Field F]
  (Z : GroupScheme (Spec (CommRingCat.of F))) [Smooth Z.X.hom] [IsAffineHom Z.X.hom]

local notation "J" => identityComponentι Z
local notation "j" => GaloisH1.onPoints (identityComponentι Z)
local notation "K" => GaloisH1.Kernel (identityComponentι Z)
local notation "R" => IdentityComponent.RationalComponentQuotient Z
local notation "π" => IdentityComponent.rationalComponentProjection Z

private theorem inj : Function.Injective j := by
  have : Mono (identityComponentι Z).hom.hom := Over.mono_of_mono_left _
  exact onPoints_injective _

local instance action : MulDistribMulAction (Gal F) (Geom (identityComponent Z)) :=
  GaloisPoint.coefficientAction F (AlgebraicClosure F) (identityComponent Z)

local instance normal : (GaloisH1.onPoints (identityComponentι Z)).range.Normal where
  conj_mem x hx g :=
    IdentityComponent.isNormal_range_identityComponentι Z _ g x (Subgroup.mem_top g) hx

private def q := QuotientGroup.mk' (GaloisH1.onPoints (identityComponentι Z)).range

private abbrev Fixed :=
  {c : Geom Z ⧸ (GaloisH1.onPoints (identityComponentι Z)).range //
    ∀ x : Geom Z, q Z x = c → ∀ σ : Gal F, q Z (σ • x) = c}

private def Represents (k : K) (x : Geom Z) : Prop :=
  ∃ z : GaloisZ1 (identityComponent Z), (Quotient.mk _ z : GaloisH1 _) = k.val ∧
    ∀ σ : Gal F, j (z.val.val σ) = x⁻¹ * (σ • x)

private theorem above (k : K) : ∃ x : Geom Z, Represents Z k x := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep k.val
  have he : GaloisH1.neutral Z = Quotient.mk _ (GaloisH1.push J z) :=
    (congrArg (GaloisH1.map J) hz |>.trans k.property).symm
  obtain ⟨x, hx⟩ := Quotient.exact he
  refine ⟨x, z, hz, fun σ => ?_⟩
  have h : j (z.val.val σ) = x⁻¹ * 1 * (σ • x) := hx σ
  exact h.trans (by rw [mul_one])

private theorem liftClass (x : Geom Z) (hx : ∀ σ : Gal F, q Z x = q Z (σ • x)) :
    ∃ k : K, Represents Z k x := by
  have h (σ : Gal F) : ∃ y : Geom (identityComponent Z), j y = x⁻¹ * (σ • x) :=
    QuotientGroup.eq.mp (hx σ)
  choose z hz using h
  have hc : ∀ σ τ : Gal F, z (σ * τ) = z σ * σ • z τ := by
    intro σ τ
    apply inj Z
    rw [map_mul, GaloisH1.onPoints_smul, hz, hz, hz, smul_mul', smul_inv', mul_smul]
    group
  have hl : IsLocallyConstant z := by
    refine IsLocallyConstant.desc _ j ?_ (inj Z)
    have he : j ∘ z = (fun y => x⁻¹ * y) ∘ (fun σ : Gal F => σ • x) := funext hz
    rw [he]
    exact (smul_locallyConstant Z x).comp _
  let c : GaloisZ1 (identityComponent Z) := ⟨⟨z, hc⟩, hl⟩
  have hk : GaloisH1.map J (Quotient.mk _ c) = GaloisH1.neutral Z := by
    symm
    apply Quotient.sound
    refine ⟨x, fun σ => ?_⟩
    change j (z σ) = x⁻¹ * 1 * σ • x
    rw [hz, mul_one]
  exact ⟨⟨_, hk⟩, c, rfl, hz⟩

variable {Z}

private theorem Represents.mul {k : K} {x : Geom Z} (h : Represents Z k x)
    (r : rationalPoints Z) : Represents Z k (geometricPoint r * x) := by
  obtain ⟨z, hz, he⟩ := h
  refine ⟨z, hz, fun σ => ?_⟩
  rw [he, smul_mul', geometricPoint_smul, mul_inv_rev]
  group

private theorem Represents.congr {k : K} {x y : Geom Z} (h : Represents Z k x)
    (e : q Z x = q Z y) : Represents Z k y := by
  obtain ⟨z, hz, he⟩ := h
  obtain ⟨b, hb⟩ := QuotientGroup.eq.mp e
  change j b = x⁻¹ * y at hb
  let w (σ : Gal F) := b⁻¹ * z.val.val σ * (σ • b)
  have hw (σ : Gal F) : j (w σ) = y⁻¹ * (σ • y) := by
    dsimp only [w]
    rw [map_mul, map_mul, map_inv, GaloisH1.onPoints_smul, hb, he, smul_mul', smul_inv']
    group
  have hc : ∀ σ τ : Gal F, w (σ * τ) = w σ * σ • w τ := by
    intro σ τ
    dsimp only [w]
    rw [z.val.property, smul_mul', smul_mul', smul_inv', mul_smul]
    group
  have hl : IsLocallyConstant w := by
    refine IsLocallyConstant.desc _ j ?_ (inj Z)
    have heq : j ∘ w = (fun t => y⁻¹ * t) ∘ (fun σ : Gal F => σ • y) := funext hw
    rw [heq]
    exact (smul_locallyConstant Z y).comp _
  refine ⟨⟨⟨w, hc⟩, hl⟩, ?_, hw⟩
  rw [← hz]
  symm
  exact Quotient.sound ⟨b, fun _ => rfl⟩

private theorem Represents.unique {k l : K} {x y : Geom Z} (h : Represents Z k x)
    (h' : Represents Z l y) (e : q Z x = q Z y) : k = l := by
  obtain ⟨z, hz, he⟩ := h.congr e
  obtain ⟨w, hw, hf⟩ := h'
  have : z = w := Subtype.ext (Subtype.ext (funext fun σ =>
    inj Z ((he σ).trans (hf σ).symm)))
  exact Subtype.ext (hz.symm.trans (this ▸ hw))

private theorem Represents.fixed {k : K} {x : Geom Z} (h : Represents Z k x) :
    ∀ y : Geom Z, q Z y = q Z x → ∀ σ : Gal F, q Z (σ • y) = q Z x := by
  intro y e σ
  obtain ⟨z, _, he⟩ := h.congr e.symm
  have hy : q Z y = q Z (σ • y) := QuotientGroup.eq.mpr ⟨_, he σ⟩
  exact hy.symm.trans e

variable [CharZero F]

private theorem Represents.transitive {k : K} {x y : Geom Z}
    (h : Represents Z k x) (h' : Represents Z k y) :
    ∃ r : rationalPoints Z, q Z (geometricPoint r * x) = q Z y := by
  obtain ⟨z, hz, he⟩ := h
  obtain ⟨w, hw, hf⟩ := h'
  obtain ⟨b, hb⟩ := Quotient.exact (hz.trans hw.symm)
  have hfix (σ : Gal F) : σ • (y * (x * j b)⁻¹) = y * (x * j b)⁻¹ := by
    have hu : w.val.val σ = b⁻¹ * z.val.val σ * σ • b := hb σ
    have ht := hf σ
    rw [hu, map_mul, map_mul, map_inv, GaloisH1.onPoints_smul, he] at ht
    have hy : σ • y = y * ((j b)⁻¹ * (x⁻¹ * (σ • x)) * (σ • j b)) := by
      rw [ht, mul_inv_cancel_left]
    rw [smul_mul', smul_inv', smul_mul', hy]
    group
  have : IsAffine Z.X.left := isAffine_of_isAffineHom Z.X.hom
  obtain ⟨r, hr⟩ := exists_geometricPoint hfix
  refine ⟨r, ?_⟩
  rw [hr]
  symm
  apply QuotientGroup.eq.mpr
  refine ⟨b⁻¹, ?_⟩
  rw [map_inv]
  group

variable (Z)

private theorem rational_mem (r : rationalPoints Z) :
    geometricPoint r ∈ (GaloisH1.onPoints J).range ↔
      r ∈ IdentityComponent.rationalIdentitySubgroup Z := by
  rw [IdentityComponent.mem_rationalIdentitySubgroup]
  constructor
  · rintro ⟨x, hx⟩
    have hf (σ : Gal F) : σ • x = x := by
      apply inj Z
      rw [GaloisH1.onPoints_smul, hx, geometricPoint_smul]
    have : IsAffine (identityComponent Z).X.left :=
      isAffine_of_isAffineHom (identityComponent Z).X.hom
    obtain ⟨b, hb⟩ := exists_geometricPoint hf
    have : IsAffine Z.X.left := isAffine_of_isAffineHom Z.X.hom
    refine ⟨b, ?_⟩
    change rationalPoints.map J b = r
    apply geometricPoint_injective
    rw [geometricPoint_map, hb, hx]
  · rintro ⟨b, hb⟩
    change rationalPoints.map J b = r at hb
    exact ⟨geometricPoint b, (geometricPoint_map J b).symm.trans (congrArg geometricPoint hb)⟩

private theorem translate_eq (x : Geom Z) (r s : rationalPoints Z) :
    q Z (geometricPoint r * x) = q Z (geometricPoint s * x) ↔ π r = π s := by
  rw [map_mul, map_mul, mul_right_cancel_iff]
  change (QuotientGroup.mk (geometricPoint r) : Geom Z ⧸ (GaloisH1.onPoints J).range) =
    QuotientGroup.mk (geometricPoint s) ↔
    (QuotientGroup.mk r : rationalPoints Z ⧸ IdentityComponent.rationalIdentitySubgroup Z) =
      QuotientGroup.mk s
  rw [QuotientGroup.eq, QuotientGroup.eq, ← geometricPoint_inv, ← geometricPoint_mul,
    rational_mem]

private theorem decomposition : Nonempty (Fixed Z ≃ K × R) := by
  choose x hx using above Z
  choose r hr using IdentityComponent.rationalComponentProjection_surjective Z
  let f : K × R → Fixed Z := fun p =>
    ⟨q Z (geometricPoint (r p.2) * x p.1), ((hx p.1).mul (r p.2)).fixed⟩
  have hi : Function.Injective f := by
    rintro ⟨k, c⟩ ⟨l, d⟩ h
    have he : q Z (geometricPoint (r c) * x k) = q Z (geometricPoint (r d) * x l) :=
      congrArg Subtype.val h
    have hkl := ((hx k).mul (r c)).unique ((hx l).mul (r d)) he
    subst l
    have hcd := (translate_eq Z (x k) (r c) (r d)).mp he
    rw [hr, hr] at hcd
    exact Prod.ext rfl hcd
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective c.val
    have he : q Z y = c.val := hy
    obtain ⟨k, hk⟩ := liftClass Z y (fun σ => he.trans (c.property y he σ).symm)
    obtain ⟨s, ht⟩ := (hx k).transitive hk
    exact ⟨(k, π s), Subtype.ext
      (((translate_eq Z (x k) (r (π s)) s).mpr (hr _)).trans (ht.trans he))⟩
  exact ⟨(Equiv.ofBijective f ⟨hi, hs⟩).symm⟩

omit [CharZero F] in
private theorem rational_one : Subsingleton R ↔ Function.Surjective (rationalPoints.map J) := by
  constructor
  · intro h r
    have he : (QuotientGroup.mk (1 : rationalPoints Z) :
        rationalPoints Z ⧸ IdentityComponent.rationalIdentitySubgroup Z) = QuotientGroup.mk r :=
      h.elim (π 1) (π r)
    rw [QuotientGroup.eq, inv_one, one_mul] at he
    exact he
  · intro h
    constructor
    intro c d
    obtain ⟨r, rfl⟩ := IdentityComponent.rationalComponentProjection_surjective Z c
    obtain ⟨s, rfl⟩ := IdentityComponent.rationalComponentProjection_surjective Z d
    apply QuotientGroup.eq.mpr
    exact h (r⁻¹ * s)

omit [CharZero F] in
private theorem product_one : Nat.card (K × R) = 1 ↔
    Subsingleton K ∧ Function.Surjective (rationalPoints.map J) := by
  rw [← rational_one, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨⟨k, c⟩, h⟩
    exact ⟨⟨fun x y => congrArg Prod.fst ((h (x, c)).trans (h (y, c)).symm)⟩,
      ⟨fun x y => congrArg Prod.snd ((h (k, x)).trans (h (k, y)).symm)⟩⟩
  · rintro ⟨hk, hr⟩
    obtain ⟨k, _⟩ := liftClass Z 1 (fun σ => by rw [smul_one])
    exact ⟨(k, π 1), fun p => Prod.ext (hk.elim _ _) (hr.elim _ _)⟩

end DescentRationalXi

open DescentRationalXi
attribute [local instance] Input.fullGroupSmooth Input.fullGroupAffine

/-- The fixed components are noncanonically a product of the pointed kernel
and the rational components. The order is one exactly when both factors are trivial. -/
theorem descentRationalXi : DescentRationalXiStatement := by
  intro F _ _ V A a
  let Z := Input.fullGroup (A := A) a
  obtain ⟨e⟩ := decomposition Z
  refine ⟨⟨e⟩, (Nat.card_congr e).trans (Nat.card_prod _ _), ?_⟩
  exact (congrArg (· = 1) (Nat.card_congr e)).to_iff.trans (product_one Z)

end Langlands.Stabilization.Descent
