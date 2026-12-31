import Langlands.Endoscopy.LieTrace.OrdinaryUnramifiedPoint
import Langlands.Endoscopy.Weighted.StandardChange

/-! # A rank bound for the regular base of ordinary transfer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- A common threshold for the good prime tests and for avoiding the
root hyperplanes in residue field descent. -/
def ordinaryRegularBound (n : ℕ) : ℕ := max (eventualBound n) (7 ^ n)

private theorem pairing_mem (D : BasedDatum) (i j : D.I) :
    D.datum.pairing i j ∈ Set.Icc (-3 : ℤ) 3 := by
  have h := D.datum.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
  have he : D.datum.pairingIn ℤ i j = D.datum.pairing i j := by
    simpa using D.datum.algebraMap_pairingIn ℤ i j
  rw [← he]
  generalize D.datum.pairingIn ℤ i j = x at h
  generalize D.datum.pairingIn ℤ j i = y at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rw [Set.mem_Icc]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h.1]; norm_num)

/-- Pairings against the simple coroots distinguish roots. -/
theorem card_roots_le_seven_pow (D : BasedDatum) {n : ℕ} (hr : Module.finrank ℤ D.X ≤ n) :
    Nat.card D.I ≤ 7 ^ n := by
  classical
  let := Fintype.ofFinite D.base.support
  let f : D.I → (D.base.support → Set.Icc (-3 : ℤ) 3) :=
    fun i j => ⟨D.datum.pairing i j, pairing_mem D i j⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have h (k : D.I) : D.datum.pairing i k = D.datum.pairing j k := by
      have hl : Submodule.span ℤ (D.datum.coroot '' D.base.support) ≤
          LinearMap.ker (D.datum.toLinearMap (D.datum.root i) -
            D.datum.toLinearMap (D.datum.root j)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨l, hl, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        exact congrArg Subtype.val (congrFun hij ⟨l, hl⟩)
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hl (D.base.coroot_mem_span_int k)))
    exact (D.datum.pairing_two_two_iff i j).mp
      ⟨(h j).trans (D.datum.pairing_same j), (h i).symm.trans (D.datum.pairing_same i)⟩
  have hc := D.base.linearIndepOn_root.linearIndependent.fintype_card_le_finrank
  refine (Nat.card_le_card_of_injective f hinj).trans ?_
  have h7 : Fintype.card (Set.Icc (-3 : ℤ) 3) = 7 := by
    have h := Int.card_fintype_Icc_of_le (-3) 3 (by decide)
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, h7]
  exact Nat.pow_le_pow_right (by decide : 0 < 7) (hc.trans hr)

theorem ordinaryRegularBound.sufficient {n : ℕ} {k : Type} [Field k] [Finite k]
    (hp : ordinaryRegularBound n < ringChar k) {D : BasedDatum} (hr : Module.finrank ℤ D.X ≤ n)
    {Γ : Type} [Group Γ] [Finite Γ] (ρ : Γ →* D.datum.Aut) :
    IsUnit (Nat.card D.datum.weylGroup : k) ∧ Nat.card D.I < Nat.card k := by
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hp
  have hg := (good_of_eventualBound (CharP.prime_ringChar k) h₁).2
  refine ⟨isUnit_iff_ne_zero.mpr (fun h => hg.weyl_order hr ρ
    ((CharP.cast_eq_zero_iff k (ringChar k) _).mp h)), ?_⟩
  let := Fintype.ofFinite k
  obtain ⟨r, _, he⟩ := FiniteField.card k (ringChar k)
  refine ((card_roots_le_seven_pow D hr).trans_lt h₂).trans_le ?_
  rw [Nat.card_eq_fintype_card, he]
  exact Nat.le_self_pow r.ne_zero _

end Langlands.Endoscopy.Weighted

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel StableOrbit Weighted.GeometricLie
open Multiplicative GroupScheme.TorusPointsTensorGalois OrdinaryContext Weighted.StableToralClassProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {y : Space H} {x z : Space G}
  {Y : ToralPoint (pinningDatum C.pinH) K} {D : OrdinaryData G H}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsAlgClosure F K] {kpt : PinnedDualTorus C.pinS}

namespace OrdinaryContext.RowModels

open Nonstandard Nonstandard.PrescribedDiagrams.Realization Langlands.Ngo.PointedDatum
open FullLevi FullLevi.CoordinateModel SplittingFieldLift
open scoped ValuativeRel

variable {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms (pinningDatum C.pinS).datum (pinningDatum C.pinS).base}
  {d : Langlands.Ngo.PointedDatum (pinningDatum C.pinS) ρG}
  {π : UnramifiedQuotient F Γ} {φ : SeparableClosure F ≃ₐ[F] K}
  {hd : RealizesPointed (C := C) d π φ} {hp : C.HasPinnedDualGroups}
  {M : IntegralModel ↥𝒪[F] F G} {N : IntegralModel ↥𝒪[F] F H}
  {hM : IsReductive M.group} {hN : IsReductive N.group}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters (pinningDatum C.pinS)}
  {es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H}
  (R : RowModels hd hp hM hN e es)

omit [IsAlgClosure F K] in
theorem regularBase {n : ℕ} (hr : Module.finrank ℤ (pinningDatum C.pinS).X ≤ n)
    (hb : ordinaryRegularBound n < ringChar (LocalField.ResidueField F)) : R.RegularBase := by
  obtain ⟨hW, hq⟩ := ordinaryRegularBound.sufficient hb hr d.parameterAction
  obtain ⟨Z, hZ, hf⟩ := ToralPoint.exists_unramifiedRegular π d.parameterAction hW hq
  exact R.regularBase_of_unramified hZ hf

/-- Absolute normalization and variation give the class parameters once the
cover alignment induces the prescribed character pairing. -/
theorem classParameters_of_alignment {n : ℕ}
    (hr : Module.finrank ℤ (pinningDatum C.pinS).X ≤ n)
    (hb : ordinaryRegularBound n < ringChar (LocalField.ResidueField F))
    (L : R.U.CoverAlignment φ C.sc C.pinSC)
    (hL : MatchesPairing (C := C) (R := R.ambient) L)
    (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1)
    (hn : ∀ y x, D.image y x → x ∈ hyperspecialLattice M → lieDiscriminantFactor F x = 1 →
      D.Δ y x = 1) : OrdinaryClassParameters R.data K D :=
  R.classParameters_of_normalized h ht hu (R.normalized L h ht hu hn hL (R.regularBase hr hb))

end OrdinaryContext.RowModels
end Langlands.Endoscopy.LieTrace
