import Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Endoscopy.LocalDuality.FiniteRecoveryProof
import Langlands.Endoscopy.LocalDuality.TorusCup

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme GaloisPointComparison LocalDuality StableRepresentatives
open private LeviDescent.regularOfConj from
  Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}

local notation "K" => AlgebraicClosure F
local notation "Γ" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "bc" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
local notation "up" => rationalExtend F (AlgebraicClosure F) G
local notation "gal" => rationalConjugate F (AlgebraicClosure F)
local notation "C" => baseChangeCoeffEquiv F (AlgebraicClosure F)

/-- In a nonempty strongly regular row the entire rational part of the
geometric orbit occurs, including for disconnected full centralizers. -/
theorem NormData.locus_eq_geometric [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] (N : NormData α θ) (E : Auxiliary θ φ) (δ : N.rows E)
    {p : rationalPoints G} (hp : p ∈ N.locus E δ.val) :
    N.locus E δ.val = {q | geometricConjugate α p q} := by
  obtain ⟨s, hs, ⟨m⟩⟩ := δ.property
  obtain ⟨y, hy⟩ := normClass _ _ _ _ N.chart N.weyl _ _ _ hs hp.2.2
  rw [N.locus_eq_fiber normClass E δ _ hp.2.2]
  ext q
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨x, hx⟩ := h
  apply LeviDescent.regularOfConj m (x := y * x)
  rw [TwistedSpace.conj_mul, hy, rationalExtend_eq_baseChangeBasePoint]
  exact hx

namespace RegularModel
variable {p : rationalPoints G} (m : RegularModel α p)

/-- The neutral fibre for the full centralizer, with locally constant cocycles. -/
abbrev ClassKernel := {a : SchemeH1 F K m.Z //
  (schemeH1Map F K m.i a).val = TwistedConjugacy.neutral _ _}

local notation "I" => rationalPoints.map (CategoryTheory.Functor.map (bc) m.i)
local notation "ZK" => rationalPoints (baseChanged F (AlgebraicClosure F) m.Z)
local notation "GK" => rationalPoints (baseChanged F (AlgebraicClosure F) G)
local notation "Zc" => TwistedConjugacy.Cocycle Γ (m.Z.affinePoints (CommAlgCat.of F K))

/-- The right conjugation convention attaches the coboundary `x σ(x)⁻¹`
to a geometric conjugator `x` from the base point to `q`. -/
def RepresentsClass (q : rationalPoints G) (a : m.ClassKernel) : Prop :=
  ∃ (x : GK) (c : Zc), (twistK α).conj x (up p) = up q ∧ Quotient.mk _ c = a.val.val ∧
    ∀ σ, I ((C m.Z).symm (c.val σ)) = x * gal G σ x⁻¹

omit [CharZero F] in
private theorem encode (x : GK) (c : Zc) :
    (∀ σ, I ((C m.Z).symm (c.val σ)) = x * gal G σ x⁻¹) ↔
    ∀ σ, m.Z.affinePointsTarget m.i (CommAlgCat.of F K) (c.val σ) =
      C G x * σ • (C G x)⁻¹ := by
  apply forall_congr'
  intro σ
  rw [← (C G).injective.eq_iff, baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply,
    map_mul, baseChangeCoeffEquiv_rationalConjugate, map_inv]
  rfl

theorem exists_class [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {q : rationalPoints G} (h : geometricConjugate α p q) : ∃ a, m.RepresentsClass q a := by
  obtain ⟨x, hx⟩ := (geometricConjugate_iff α p q).mp h
  obtain ⟨z, hz, he⟩ := exists_cocycle α m.represents hx
  let c : Zc := ⟨fun σ => C m.Z (z σ), fun σ τ => by
    dsimp only
    rw [hz.1 σ τ, map_mul, baseChangeCoeffEquiv_rationalConjugate]; rfl⟩
  have hc : IsLocallyConstant c.val := by
    apply (continuousFiniteRecovery F K m.Z c).1.mpr
    simpa only [c, MulEquiv.symm_apply_apply] using hz
  have hval : ∀ σ, I ((C m.Z).symm (c.val σ)) = x * gal G σ x⁻¹ := by
    simpa only [c, MulEquiv.symm_apply_apply] using he
  refine ⟨⟨lcClass c hc, ?_⟩, x, c, hx, rfl, hval⟩
  symm
  apply Quotient.sound
  refine ⟨(C G x)⁻¹, fun σ => ?_⟩
  change m.Z.affinePointsTarget m.i (CommAlgCat.of F K) (c.val σ) = (C G x)⁻¹⁻¹ * 1 * σ • (C G x)⁻¹
  rw [inv_inv, mul_one]
  exact (m.encode x c).mp hval σ

omit [CharZero F] in
private theorem decode_mul (s : ZK) (c : Zc) (σ : Γ) :
    (C m.Z).symm ((C m.Z s)⁻¹ * c.val σ * σ • C m.Z s) =
      s⁻¹ * (C m.Z).symm (c.val σ) * gal m.Z σ s := by
  apply (C m.Z).injective
  rw [MulEquiv.apply_symm_apply, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_rationalConjugate]
  rfl

variable {m} {q r : rationalPoints G} {a b : m.ClassKernel}

theorem RepresentsClass.conjugate [IsAffineHom G.X.hom]
    (h : m.RepresentsClass q a) (h' : m.RepresentsClass r a) :
    ∃ g, (rationalTwist α).conj g q = r := by
  obtain ⟨x, c, hx, hc, he⟩ := h
  obtain ⟨y, d, hy, hd, hf⟩ := h'
  obtain ⟨t, ht⟩ := Quotient.exact (hc.trans hd.symm)
  obtain ⟨s, rfl⟩ := (C m.Z).surjective t
  apply conj_of_common_representative α m.represents hx hy
    (fun σ => (C m.Z).symm (c.val σ)) 1 s
  · intro σ
    rw [map_one, inv_one, one_mul, mul_one, he]
  · intro σ
    rw [← hf, ht σ, m.decode_mul]

omit [CharZero F] in
theorem RepresentsClass.translate (h : m.RepresentsClass q a) (g : rationalPoints G) :
    m.RepresentsClass ((rationalTwist α).conj g q) a := by
  obtain ⟨x, c, hx, hc, he⟩ := h
  refine ⟨x * up g, c, ?_, hc, fun σ => ?_⟩
  · rw [TwistedSpace.conj_mul, hx, conj_ext]
  · rw [he, mul_inv_rev, map_mul, map_inv (gal G σ) (up g), rationalConjugate_rationalExtend]
    group

omit [CharZero F] in
theorem RepresentsClass.unique (h : m.RepresentsClass q a) (h' : m.RepresentsClass q b) :
    a = b := by
  obtain ⟨x, c, hx, hc, he⟩ := h
  obtain ⟨y, d, hy, hd, hf⟩ := h'
  have hfix : (twistK α).conj (x * y⁻¹) (up p) = up p := by
    rw [TwistedSpace.conj_mul, hx, ← hy, ← TwistedSpace.conj_mul, mul_inv_cancel,
      twistedSpace_conj_one]
  obtain ⟨s, hs⟩ := mem_range_of_fixed m.represents _ ((conj_eq_self_iff α p _).mp hfix)
  have : Mono m.i.hom.hom := m.represents.1
  apply Subtype.ext
  apply Subtype.ext
  rw [← hc, ← hd]
  apply Quotient.sound
  refine ⟨C m.Z s, fun σ => ?_⟩
  apply (C m.Z).symm.injective
  rw [m.decode_mul]
  apply map_injective m.i
  have hgal : gal G σ (I s) = I (gal m.Z σ s) :=
    rationalConjugate_naturality F K m.i σ s
  rw [hf, map_mul, map_mul, map_inv (I) s, he, ← hgal, hs, map_mul,
    map_inv (gal G σ) y, map_inv (gal G σ) x]
  group

theorem exists_point [IsAffineHom G.X.hom] (a : m.ClassKernel) : ∃ q, m.RepresentsClass q a := by
  obtain ⟨c, _, hc⟩ := a.val.property
  have h := a.property.symm
  change TwistedConjugacy.neutral _ _ = mapH1 _ _ a.val.val at h
  rw [← hc] at h
  obtain ⟨t, ht⟩ := Quotient.exact h
  obtain ⟨x, hx⟩ := (C G).surjective t⁻¹
  have he : ∀ σ, I ((C m.Z).symm (c.val σ)) = x * gal G σ x⁻¹ := by
    apply (m.encode x c).mpr
    intro σ
    rw [hx, inv_inv]
    exact (ht σ).trans (by rw [mul_one])
  have hfixed (σ : Γ) :
      gal G σ ((twistK α).conj x (up p)) = (twistK α).conj x (up p) := by
    have hs : (twistK α).conj (x * gal G σ x⁻¹) (up p) = up p := by
      rw [← he, conj_eq_self_iff]
      apply (mem_endomorphismFixedSubgroup _ _).mp
      rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange, ← m.represents.2,
        ← SubgroupFunctor.range_baseChangeHom]
      exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
    rw [gal_conj, rationalConjugate_rationalExtend]
    exact (congrArg ((twistK α).conj (gal G σ x)) hs.symm).trans (by
      rw [← TwistedSpace.conj_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one])
  obtain ⟨q, hq⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K (G := G) _ hfixed
  exact ⟨q, x, c, hq.symm, hc, he⟩

end RegularModel

namespace NormData.Representatives

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
  {N : NormData α θ} {E : Auxiliary θ φ} {δ : Regular φ} (R : N.Representatives E δ)
  {p : rationalPoints G} (m : RegularModel α p) (hp : p ∈ N.locus E δ)

include hp in
theorem classParametrization :
    ∃ e : ↥R.reps ≃ m.ClassKernel, ∀ i, m.RepresentsClass i.val.val (e i) := by
  have h := N.locus_eq_geometric E ⟨δ, hp.1⟩ hp
  have he (i : ↥R.reps) : ∃ a, m.RepresentsClass i.val.val a := by
    apply m.exists_class
    exact (Set.ext_iff.mp h _).mp (R.classes.mem i)
  choose f hf using he
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro i j hij
    have hi := hf i
    rw [hij] at hi
    obtain ⟨g, hg⟩ := hi.conjugate (hf j)
    exact R.classes.separates i j ⟨g, Subgroup.mem_top _, hg⟩
  · intro a
    obtain ⟨q, hq⟩ := RegularModel.exists_point a
    have hmem : q ∈ N.locus E δ := by
      rw [h]
      obtain ⟨x, _, hx, _⟩ := hq
      exact (geometricConjugate_iff α p q).mpr ⟨x, hx⟩
    obtain ⟨i, g, _, hg⟩ := R.classes.covers q hmem
    have hi := (hf i).translate g
    rw [hg] at hi
    exact ⟨i, hi.unique hq⟩

/-- Rational conjugacy classes in a matching row in the coordinates of
the full twisted centralizer at any chosen source point of that row. -/
def classEquiv (hp : p ∈ N.locus E δ) : ↥R.reps ≃ m.ClassKernel :=
  (R.classParametrization m hp).choose

theorem classEquiv_spec (hp : p ∈ N.locus E δ) (i : ↥R.reps) :
    m.RepresentsClass i.val.val (R.classEquiv m hp i) :=
  (R.classParametrization m hp).choose_spec i

end NormData.Representatives
end Langlands.Endoscopy.SimultaneousTransfer
