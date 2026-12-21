import Langlands.Endoscopy.CoTempered.RationalOperatorStatement

/-! # Comparing the concrete and rational Aubert operators -/

noncomputable section
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily
open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup Langlands.Endoscopy.Classification
open Packet

universe u v t w k i o

namespace RationalRealization

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

/-- The chart transports the open subgroup basis at the identity. -/
theorem nonarchimedean [IsTopologicalGroup G] (D : RationalRealization F G) :
    NonarchimedeanGroup G :=
  NonarchimedeanGroup.nonarchimedean_of_emb D.equiv.toMonoidHom
    D.equiv.toHomeomorph.isOpenEmbedding

section
variable [LocallyCompactSpace G] [NonarchimedeanGroup G] (D : RationalRealization F G)

/-- The pullback of the concrete operator is the rational operator applied to
pullback, for every virtual class. -/
theorem classMap_concreteOp :
    D.classMap.comp D.concreteOp.{u,v} = D.op.comp D.classMap := by
  refine GroupTransport.alternatingOperator_transport.{u,u,u,max (u+1) v}
    D.standardP D.standardM D.standardU (parabolic D.chart.i D.chart.ν)
    (levi D.chart.i D.chart.ν) (unipotent D.chart.i D.chart.ν)
    D.standardDecomp D.rationalDecomp D.standardClosed D.rationalClosed D.standardFinite
    (canonicalStandardParabolicFiniteLength.{u,v} D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength)
    D.equiv (Equiv.refl D.chart.Roots) ?_ ?_ ?_ <;>
      intro I <;> rw [Equiv.finsetCongr_refl, Equiv.refl_apply] <;> exact D.mem_standard _

/-- The same series and sign work on the concrete group. -/
theorem isAubertDual_iff (π σ : SmoothRep.{0,u,max (u+1) v} ℂ G) :
    D.IsAubertDual π σ ↔
      ∃ (I : Finset D.chart.Roots) (_ : D.InSeries I π) (hπ : π.HasFiniteLength)
        (hσ : σ.HasFiniteLength),
        D.concreteOp (ofRepresentation π hπ) = (-1 : ℤ) ^ I.card • ofRepresentation σ hσ := by
  unfold IsAubertDual
  refine exists_congr fun I => exists_congr fun _ => exists_congr fun hπ => exists_congr fun hσ => ?_
  have he := LinearMap.congr_fun D.classMap_concreteOp (ofRepresentation π hπ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at he
  rw [← he, ← map_zsmul]
  exact (pullbackEquiv.{u,u,max (u+1) v} D.equiv).injective.eq_iff

open LocalGroup.ConnectedSystem in
private theorem sign_product {R : Type*} [Fintype R] (z : ℕ) (I J : Finset R) :
    (-1 : ℤ) ^ exponent z I * (-1 : ℤ) ^ exponent z J =
      (-1 : ℤ) ^ I.card * (-1 : ℤ) ^ J.card := by
  rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (I.card + J.card)]
  have hI := Finset.card_le_univ I
  have hJ := Finset.card_le_univ J
  unfold exponent
  congr 1
  omega

open LocalGroup.ConnectedSystem in
/-- The support-adjusted sum in the relative-rank convention (`z = 0`) or
the split-center convention (`z = D.chart.centerRank`). -/
theorem isAubertDual_iff_sum (π σ : SmoothRep.{0,u,max (u+1) v} ℂ G)
    (hπ : π.HasFiniteLength) (hσ : σ.HasFiniteLength) (z : ℕ) :
    D.IsAubertDual π σ ↔
      ∃ (I : Finset D.chart.Roots) (_ : D.InSeries I π),
        ofRepresentation σ hσ = (-1 : ℤ) ^ exponent z I •
          ∑ J : Finset D.chart.Roots, (-1 : ℤ) ^ exponent z J •
            ofRepresentation ((inductionJacquetFunctor.{u,max (u+1) v}
              (D.standardDecomp J) (D.standardClosed J)).obj π)
              (inductionJacquet_hasFiniteLength.{u,u,max (u+1) v} D.standardP D.standardM D.standardU
                D.standardDecomp D.standardClosed D.standardFinite J π hπ) := by
  rw [D.isAubertDual_iff]
  refine exists_congr fun I => exists_congr fun _ => ?_
  have cancel (x : FiniteLengthGrothendieckGroup.{0,u,max (u+1) v} ℂ G) :
      (-1 : ℤ) ^ I.card • (-1 : ℤ) ^ I.card • x = x := by
    rw [← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  have hs : (-1 : ℤ) ^ I.card • D.concreteOp (ofRepresentation π hπ) =
      (-1 : ℤ) ^ exponent z I •
        ∑ J : Finset D.chart.Roots, (-1 : ℤ) ^ exponent z J •
          ofRepresentation _ (inductionJacquet_hasFiniteLength.{u,u,max (u+1) v}
            D.standardP D.standardM D.standardU
            D.standardDecomp D.standardClosed D.standardFinite J π hπ) := by
    rw [concreteOp, alternatingOperator_ofRepresentation, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← mul_smul, ← mul_smul, sign_product]
  rw [← hs]
  constructor
  · rintro ⟨_, _, h⟩
    rw [h, cancel]
  · intro h
    refine ⟨hπ, hσ, ?_⟩
    rw [h, cancel]

end

/-- The criterion on the chosen open identity subgroup, applied to representations
of this subgroup itself. -/
theorem identity_isAubertDual_iff (L : LocalGroup.{u})
    (D : RationalRealization F L.identity.toSubgroup)
    (π σ : SmoothRep.{0,u,max (u+1) v} ℂ L.identity.toSubgroup) :
    letI : LocallyCompactSpace L.identity.toSubgroup := L.identity.isOpen.locallyCompactSpace
    letI := D.nonarchimedean
    D.IsAubertDual π σ ↔
      ∃ (I : Finset D.chart.Roots) (_ : D.InSeries I π) (hπ : π.HasFiniteLength)
        (hσ : σ.HasFiniteLength),
        D.concreteOp (ofRepresentation π hπ) = (-1 : ℤ) ^ I.card • ofRepresentation σ hσ := by
  let : LocallyCompactSpace L.identity.toSubgroup := L.identity.isOpen.locallyCompactSpace
  let := D.nonarchimedean
  exact D.isAubertDual_iff π σ

/-- For irreducible packet models the two finite-length witnesses are automatic. -/
theorem packet_isAubertDual_iff {W : Type t} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{t,w,k,i,u,max (u+1) v,o} K) (H : B.C.G)
    (D : RationalRealization F (B.Y.group H).X) (π σ : B.S.Irr H) :
    letI := D.nonarchimedean
    D.IsAubertDual ((B.Y.group H).model π) ((B.Y.group H).model σ) ↔
      ∃ (I : Finset D.chart.Roots) (_ : D.InSeries I ((B.Y.group H).model π)),
        D.concreteOp (ofRepresentation _ (LocalGroup.ConnectedSystem.length π)) =
          (-1 : ℤ) ^ I.card • ofRepresentation _ (LocalGroup.ConnectedSystem.length σ) := by
  let := D.nonarchimedean
  refine (D.isAubertDual_iff _ _).trans ?_
  constructor
  · rintro ⟨I, hI, _, _, h⟩
    exact ⟨I, hI, h⟩
  · rintro ⟨I, hI, h⟩
    exact ⟨I, hI, LocalGroup.ConnectedSystem.length π, LocalGroup.ConnectedSystem.length σ, h⟩

end RationalRealization

theorem rationalOperatorStatement : RationalOperatorStatement.{u,v} := by
  intro F _ _ _ _ G _ _ _ _ D
  exact ⟨D.classMap_concreteOp, D.isAubertDual_iff⟩

end Langlands.Endoscopy.CoTempered
