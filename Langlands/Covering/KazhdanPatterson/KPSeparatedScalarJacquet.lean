import Langlands.Covering.KazhdanPatterson.KPJacquetInductionCount
import Langlands.Covering.KazhdanPatterson.KPTwoBlockScalarSeparation
import Langlands.Representation.Geometric.CentralScalarGradeComparison

/-! # The scalar grade in a two-block self-Jacquet filtration -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- The value at the power of the unit-coefficient scalar lift, expressed using the
value at the section lift of the scalar power. -/
def kpBlockScalarPowerValue {s : ℕ} (V : KPFamilyRep K H c ε D s) (a : Fˣ) : ℂ :=
  (ε.val (coverScalarPower (𝒢 s) n a).left : ℂ) * kpScalarPowerValue V a

include hn hA in
/-- The two choices of lift give the same modulus. -/
theorem norm_kpBlockScalarPowerValue {s : ℕ} (V : KPFamilyRep K H c ε D s) (a : Fˣ) :
    ‖kpBlockScalarPowerValue K H c D ε V a‖ = ‖kpScalarPowerValue V a‖ := by
  rw [kpBlockScalarPowerValue, norm_mul, norm_coverScalarPower_coefficient hn K H c ε hA, one_mul]

private theorem scalar_action_of_weakSupport
    (hmd : ∀ (s : ℕ) (T : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle T (fun k => K (T.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (T.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {B : BlockShape r} {hB : 0 < B.length}
    {π : ∀ j : Fin B.length, KPFamilyRep K H c ε D (B.size j)}
    {m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun j => K (B.size j)) H c) (𝒢 r) (MonoidHom.id _) (B.leviEmbedding F)}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B}
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
      (fun j => K (B.size j)) H c m hA (fun j => D (B.size j)) hB π ω τ)
    {i : Fin B.length} (hπ : letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    {U : Multiset (KPWeakClass hn K H c D ε)}
    (hU : IsKPWeakCuspidalSupport hn hA K H c D ε (π i) U) (a : Fˣ) :
    letI := (D r).topology
    ∀ v : τ.obj, τ.obj.representation
      (coveredLeviBlockScalarPower B (𝒢 r) (fun j => K (B.size j)) H c m n i a) v =
        kpBlockScalarPowerValue K H c D ε (π i) a • v := by
  rw [kpBlockScalarPowerValue, hU.scalarPowerValue_eq_prod hn K H c D ε hA hmd hπ a]
  exact hτ.blockScalarPower_action_of_weakSupport hn K H c D ε hA hmd B hB π m ω τ i hπ hU a

set_option maxHeartbeats 8000000 in
/-- In the self-Jacquet module of a two-block induction with separated weak support, a
nonzero subquotient on which the chosen block power acts by the inducing scalar is
irreducible. Only the identity grade can have an irreducible constituent with that scalar. -/
theorem isIrreducible_of_scalar_subquotient_kpLeviJacquet_kpLeviInduction
    (hmd : ∀ (s : ℕ) (T : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle T (fun k => K (T.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (T.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {I : Finset (Fin (r - 1))}
    (hlen : (kpRootShape r I).length = 2) {hB : 0 < (kpRootShape r I).length}
    {π : ∀ j : Fin (kpRootShape r I).length, KPFamilyRep K H c ε D ((kpRootShape r I).size j)}
    (hπ : ∀ j, letI := (D ((kpRootShape r I).size j)).topology; (π j).obj.IsIrreducible)
    {m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I) (fun j => K ((kpRootShape r I).size j)) H c)
      (𝒢 r) (MonoidHom.id _) ((kpRootShape r I).leviEmbedding F)}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (kpRootShape r I)}
    (hτ : IsGenuineMetaplecticTensorProduct (kpRootShape r I) n (𝒢 r) hn (D r) ε
      (fun j => K ((kpRootShape r I).size j)) H c m hA
      (fun j => D ((kpRootShape r I).size j)) hB π ω τ)
    {i : Fin (kpRootShape r I).length} {d : ℕ} {a : Fˣ} {b : ℝ}
    (hsep : HasKPSeparatedWeakSupport hn K H c D ε hA (kpRootShape r I) π i d a b) :
    letI := (D r).topology
    ∀ (W : SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 r) I)) [Nontrivial W],
      W.IsSubquotient ((kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
        ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj τ.obj)) →
      (∀ w : W, W.representation
        (coveredLeviBlockScalarPower (kpRootShape r I) (𝒢 r)
          (fun j => K ((kpRootShape r I).size j)) H c m n i a) w =
        kpBlockScalarPowerValue K H c D ε (π i) a • w) → W.IsIrreducible := by
  classical
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  intro W _ hW hWscalar
  let B := kpRootShape r I
  let z : kpStandardLevi (𝒢 r) I :=
    coveredLeviBlockScalarPower B (𝒢 r) (fun j => K (B.size j)) H c m n i a
  let c₀ := kpBlockScalarPowerValue K H c D ε (π i) a
  let Jac := kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)
  let Ind := kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)
  let X := Jac.obj (Ind.obj τ.obj)
  have hXfin : X.HasFiniteLength :=
    kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_isIrreducible (𝒢 r) (D r) hn
      (Finset.subset_univ I) (Finset.subset_univ I) τ.obj hτ.1
  let P := (kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ
  let Q := (kpNormalizedJacquet (𝒢 r) (D r) hn ε B).obj P
  let eQ : Q.obj ≅ X := kpNormalizedJacquetWholeLeviIso (𝒢 r) (D r) hn ε I P ≪≫
    Jac.mapIso (kpNormalizedInductionWholeLeviIso (𝒢 r) (D r) hn ε I τ)
  obtain ⟨l, s, e, hs⟩ := kpLeviGeometricLemma F r n (𝒢 r) (D r) hn I I Finset.univ
    (Finset.subset_univ I) (Finset.subset_univ I) τ.obj
  let one : KPLeviMinimalReps I I Finset.univ :=
    ⟨1, ⟨fun j => Geometric.index_strictMono B j, fun j => Geometric.index_strictMono B j⟩, one_mem _⟩
  let j₀ := e.symm one
  have hj₀ : (e j₀).val = (1 : Equiv.Perm (Fin r)) := congrArg Subtype.val (e.apply_symm_apply one)
  let T : SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 r) I) := τ.obj
  obtain ⟨e₀⟩ : Nonempty (s.smoothGradedObject j₀ ≅ T) := by
    obtain ⟨Iw, Jw, hIw, hJw, g, -, hgP, hIwc, hg, ⟨eg⟩⟩ := hs j₀
    have hgP1 : projection (𝒢 r) g = 1 := by rw [hgP, hj₀, map_one]
    have hgI : g ∈ kpStandardLevi (𝒢 r) I := by
      rw [mem_kpStandardLevi, hgP1]
      exact one_mem _
    have hIwI : Iw = I := eq_of_forall_mem_kpStandardLevi_iff (𝒢 r) fun x =>
      ⟨fun hx => ((hIwc x).mp hx).1, fun hx => (hIwc x).mpr
        ⟨hx, mul_mem (mul_mem hgI hx) (inv_mem hgI)⟩⟩
    have hJwI : Jw = I := eq_of_forall_mem_kpStandardLevi_iff (𝒢 r) fun x => by
      rw [hg x, hIwI]
      constructor
      · intro hx
        simpa [mul_assoc] using mul_mem (mul_mem hgI hx) (inv_mem hgI)
      · intro hx
        exact mul_mem (mul_mem (inv_mem hgI) hx) hgI
    exact ⟨eg ≪≫ kpGeometricIdentityGradeIso (𝒢 r) (D r) hn hIw hJw hIwI hJwI g hgI hg T⟩
  have hτscalar : ∀ v : T, T.representation z v = c₀ • v := by
    obtain ⟨U, hU, -⟩ := hsep.2.2 i
    exact scalar_action_of_weakSupport hn K H c D ε hA hmd hτ (hπ i) hU a
  have hs' : s.HasSingleScalarGrade z c₀ j₀ := by
    refine ⟨SmoothRep.isIrreducible_of_iso e₀.symm hτ.1, ?_, ?_⟩
    · intro v
      apply SmoothRep.hom_hom_injective e₀
      calc
        _ = T.representation z (SmoothRep.hom e₀.hom v) :=
          (SmoothRep.hom e₀.hom).isIntertwining _ _ z v
        _ = c₀ • SmoothRep.hom e₀.hom v := hτscalar _
        _ = _ := (map_smul (SmoothRep.hom e₀.hom) c₀ v).symm
    · intro j hj V hV hVG hVscalar
      have hne : (e j).val ≠ 1 := fun h => hj (e.injective (Subtype.ext (h.trans hj₀.symm)))
      obtain ⟨Iw, Jw, hIw, hJw, g, -, hgP, -, hg, ⟨eg⟩⟩ := hs j
      have hVX : V.IsSubquotient X := smoothSubquotientTransitivity ℂ _ X (s.smoothGradedObject j)
        V hVG (s.smoothGradedObject_isSubquotient j)
      let Y : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B :=
        ⟨V, GenuineSmoothRep.property_of_subquotient _ ε (hVX.of_iso_right eQ.symm) Q.property⟩
      obtain ⟨π', ω', hπ', hY⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
        B n (𝒢 r) hn (D r) ε (fun j => K (B.size j)) H c m hA (fun j => D (B.size j)) hB
        Y hV (leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn B V hV)
      obtain ⟨J, hJ, cls, dst, hflow⟩ :=
        exists_isKPWeakCuspidalFlow_of_isSubquotient_kpGeometricGrade hn K H c D ε hA hmd
          hB hB π π' hπ hπ' m m ω ω' τ Y hτ hY hIw hJw (e j).property.1 g hgP hg (hVG.of_iso_right eg)
      have hlt := hflow.norm_scalarPowerValue_lt_of_separated_support hn K H c D ε hA
        hmd hlen (e j).property.1 hne hπ (hπ' i) hsep
      have hYscalar := scalar_action_of_weakSupport hn K H c D ε hA hmd hY (hπ' i) (hflow.2.2.2 i) a
      obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero _ hV
      have hval : c₀ = kpBlockScalarPowerValue K H c D ε (π' i) a :=
        smul_left_injective ℂ hv ((hVscalar v).symm.trans (hYscalar v))
      have hnorm := congrArg norm hval
      change ‖kpBlockScalarPowerValue K H c D ε (π i) a‖ = _ at hnorm
      rw [norm_kpBlockScalarPowerValue hn K H c D ε hA, norm_kpBlockScalarPowerValue hn K H c D ε hA] at hnorm
      exact (ne_of_lt hlt) hnorm
  exact ObjectRepFiltration.isIrreducible_of_scalar_subquotient hs' hXfin hW hWscalar

end Langlands.KazhdanPatterson
