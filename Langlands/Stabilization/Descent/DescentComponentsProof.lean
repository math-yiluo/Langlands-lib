import Langlands.Stabilization.Descent.DescentComponents

/-! # Proof of the fixed component description of the descent fibre -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy

namespace DescentComponents

variable {Γ I G : Type} [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
  [MulDistribMulAction Γ I] [MulDistribMulAction Γ G]
  {D : DescentInclusion Γ I G} (C : DescentComponents D)

private theorem mem (z : C.Z) : C.i z ∈ D.j.range ↔ C.π z = 1 := by
  change z ∈ D.j.range.comap C.i ↔ _
  rw [← C.kernel, MonoidHom.mem_ker]

private theorem eligible (z : C.Z) : C.i z ∈ D.Y ↔ C.π z ∈ fixedGroup Γ C.Q := by
  change (∀ σ : Γ, C.i z * (σ • C.i z)⁻¹ ∈ D.j.range) ↔ ∀ σ : Γ, σ • C.π z = C.π z
  apply forall_congr'
  intro σ
  rw [← C.equivariant, ← map_inv, ← map_mul, C.mem, map_mul, map_inv, C.compatible,
    mul_inv_eq_one, eq_comm]

private abbrev dc (z : C.Z) := DoubleCoset.mk D.j.range (fixedGroup Γ G) (C.i z)

private lemma compare (x y : C.Z) (hx : C.π x ∈ fixedGroup Γ C.Q)
    (hy : C.π y ∈ fixedGroup Γ C.Q) :
    ((⟨C.π x, hx⟩ : fixedGroup Γ C.Q) : fixedGroup Γ C.Q ⧸ C.rational.range) =
      (⟨C.π y, hy⟩ : fixedGroup Γ C.Q) ↔ C.dc x = C.dc y := by
  rw [QuotientGroup.eq, DoubleCoset.eq]
  constructor
  · rintro ⟨r, er⟩
    have hr : C.π r.val = (C.π x)⁻¹ * C.π y := congrArg Subtype.val er
    refine ⟨C.i (y * (x * r.val)⁻¹), (C.mem _).mpr ?_, C.i r.val, ?_, ?_⟩
    · rw [map_mul, map_inv, map_mul, hr, mul_inv_cancel_left, mul_inv_cancel]
    · intro σ
      rw [← C.equivariant, r.property σ]
    · rw [map_mul, map_inv, map_mul]
      group
  · rintro ⟨a, ha, g, hg, e⟩
    obtain ⟨t, rfl⟩ := C.contains ha
    let r := (t * x)⁻¹ * y
    have hr : C.i r = g := by
      unfold r
      rw [map_mul, map_inv, map_mul, e, inv_mul_cancel_left]
    have hfix : r ∈ fixedGroup Γ C.Z := by
      intro σ
      apply C.inj
      rw [C.equivariant, hr, hg σ]
    refine ⟨⟨r, hfix⟩, Subtype.ext ?_⟩
    change C.π r = (C.π x)⁻¹ * C.π y
    unfold r
    rw [map_mul, map_inv, map_mul, (C.mem t).mp ha, one_mul]

private abbrev Cosets := fixedGroup Γ C.Q ⧸ C.rational.range

private def lift (q : C.Cosets) : C.Z := Function.surjInv C.onto q.out.val

private lemma lift_eq (q : C.Cosets) : C.π (C.lift q) = q.out.val := Function.surjInv_eq _ _

private lemma lift_fixed (q : C.Cosets) : C.π (C.lift q) ∈ fixedGroup Γ C.Q := by
  rw [C.lift_eq]
  exact q.out.property

private def project (q : C.Cosets) : C.fibre :=
  ⟨C.dc (C.lift q), _, ⟨_, (C.eligible _).mpr (C.lift_fixed q), 1, (fixedGroup Γ G).one_mem,
    (mul_one _).symm⟩, rfl⟩

private lemma lift_coset (q : C.Cosets) :
    ((⟨C.π (C.lift q), C.lift_fixed q⟩ : fixedGroup Γ C.Q) : C.Cosets) = q := by
  rw [show (⟨C.π (C.lift q), C.lift_fixed q⟩ : fixedGroup Γ C.Q) = q.out from
    Subtype.ext (C.lift_eq q)]
  exact q.out_eq'

private lemma project_eq (z : C.Z) (h : C.π z ∈ fixedGroup Γ C.Q) :
    (C.project (⟨C.π z, h⟩ : fixedGroup Γ C.Q)).val = C.dc z :=
  (C.compare _ z (C.lift_fixed _) h).mp (C.lift_coset _)

private lemma bijective : Function.Bijective C.project := by
  constructor
  · intro a b e
    have er := (C.compare _ _ (C.lift_fixed a) (C.lift_fixed b)).mpr (congrArg Subtype.val e)
    rwa [C.lift_coset, C.lift_coset] at er
  · rintro ⟨_, y, ⟨z, hz, g, hg, rfl⟩, rfl⟩
    have h := (C.eligible z).mp hz
    refine ⟨(⟨C.π z, h⟩ : fixedGroup Γ C.Q), Subtype.ext ((C.project_eq z h).trans ?_)⟩
    exact DoubleCoset.eq.mpr ⟨1, D.j.range.one_mem, g, hg, by rw [one_mul]⟩

private theorem index_eq : Nat.card C.rational.range = C.rationalIndex := by
  have hk : C.rational.ker = D.j.range.comap (C.i.comp (fixedGroup Γ C.Z).subtype) := by
    ext z
    change C.rational z = 1 ↔ C.i z.val ∈ D.j.range
    rw [C.mem]
    exact Subtype.ext_iff
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange C.rational).toEquiv, hk]
  rfl

end DescentComponents

theorem descentComponents : DescentComponentsStatement := by
  intro Γ I G _ _ _ _ _ _ D C
  let e := Equiv.ofBijective C.project C.bijective
  refine ⟨C.eligible, ⟨e, C.project_eq⟩, Set.finite_coe_iff.mp (Finite.of_equiv _ e),
    C.index_eq, ?_⟩
  rw [← C.index_eq, ← Nat.card_congr e]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup C.rational.range).symm

end Langlands.Stabilization.Descent
