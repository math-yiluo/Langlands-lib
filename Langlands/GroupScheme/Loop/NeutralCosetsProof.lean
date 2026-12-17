import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.GroupScheme.HenselianComponentsProof
import Langlands.GroupScheme.Loop.CosetComparisonProof
import Langlands.GroupScheme.Loop.IntegralityProof
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Computing the finite kernel by integral sections -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

/-- A commutative diagram with isomorphic generic groups and surjective bottom
projections gives a short exact sequence for the two quotients. -/
private theorem compareQuotients {M₀ M L₀ L C : Type*} {P₀ P : Type*}
    [Group M₀] [Group M] [Group L₀] [Group L] [Group C] [Group P₀] [Group P]
    (j : M₀ →* M) (a₀ : M₀ →* L₀) (a : M →* L) (f : L₀ →* L)
    (r : M →* C) (q₀ : L₀ →* P₀) (q : L →* P) (t : P₀ → P)
    (ha : Function.Injective a) (hf : Function.Bijective f)
    (hj : ∀ y, f (a₀ y) = a (j y)) (hr : Function.Surjective r) (hk : r.ker = j.range)
    (h₀ : Function.Surjective q₀) (e₀ : q₀.ker = a₀.range)
    (h : Function.Surjective q) (e : q.ker = a.range) (ht : ∀ x, t (q₀ x) = q (f x)) :
    ∃ δ : C →* P₀, ∃ p : P₀ →* P,
      (∀ y x, f x = a y → δ (r y) = q₀ x) ∧ (∀ z, p z = t z) ∧
      Function.Injective δ ∧ δ.range = p.ker ∧ Function.Surjective p := by
  let b := MulEquiv.ofBijective f hf
  let d := q₀.comp (b.symm.toMonoidHom.comp a)
  have hd (y : M) : d y = q₀ (b.symm (a y)) := rfl
  have hb (x : L₀) : b.symm (f x) = x := b.symm_apply_apply x
  have hb' (y : L) : f (b.symm y) = y := b.apply_symm_apply y
  have hker : r.ker = d.ker := by
    rw [hk]
    ext y
    rw [MonoidHom.mem_ker, hd, ← MonoidHom.mem_ker, e₀]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, by rw [← hj, hb]⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, ha (by rw [← hj, hz, hb'])⟩
  let δ := r.liftOfSurjective hr ⟨d, hker.le⟩
  have hδ (y : M) : δ (r y) = d y :=
    r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hr) ⟨d, hker.le⟩ y
  let p : P₀ →* P := {
    toFun := t
    map_one' := by simpa only [map_one] using ht 1
    map_mul' := by
      intro x y
      obtain ⟨u, rfl⟩ := h₀ x
      obtain ⟨v, rfl⟩ := h₀ y
      rw [← map_mul, ht, ht, ht, map_mul, map_mul] }
  have hp (x : L₀) : p (q₀ x) = q (f x) := ht x
  refine ⟨δ, p, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro y x hx
    rw [hδ, hd, ← hx, hb]
  · intro u v huv
    obtain ⟨x, rfl⟩ := hr u
    obtain ⟨y, rfl⟩ := hr v
    rw [hδ, hδ, ← d.div_mem_ker_iff, ← hker] at huv
    exact r.div_mem_ker_iff.mp huv
  · ext z
    rw [MonoidHom.mem_ker]
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨y, rfl⟩ := hr c
      rw [hδ, hd, hp, hb', ← MonoidHom.mem_ker, e]
      exact ⟨y, rfl⟩
    · obtain ⟨x, rfl⟩ := h₀ z
      rw [hp, ← MonoidHom.mem_ker, e]
      rintro ⟨y, hy⟩
      exact ⟨r y, by rw [hδ, hd, hy, hb]⟩
  · intro z
    obtain ⟨x, rfl⟩ := h z
    obtain ⟨y, rfl⟩ := hf.2 x
    exact ⟨q₀ y, hp y⟩

variable {K : Type u} [Field K]
local notation "k₀" => CommRingCat.of K
local notation "A₀" => CommAlgCat.of (CommRingCat.of K) K

private theorem discHenselian : HenselianLocalRing (PowerSeries K) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries K)) (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  constructor
  intro f hf x hx hu
  exact HenselianRing.is_henselian f hf x hx (hu.map _)

variable {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}

theorem targetLoop_sectionLoop (i : H ⟶ G) (x : rationalPoints H) :
    targetLoop i (sectionLoop H x) = sectionLoop G (rationalPoints.map i x) := by
  have h : H.affinePointsTarget i ((disc k₀).obj A₀) (sectionPositive H x) =
      sectionPositive G (rationalPoints.map i x) := by
    change ((discOverId (K := K)).hom ≫ x) ≫ i.hom.hom =
      (discOverId (K := K)).hom ≫ x ≫ i.hom.hom
    exact Category.assoc _ _ _
  change H.affinePointsTarget i _ (H.affinePointMap ((restrict k₀).app A₀) (sectionPositive H x)) =
    G.affinePointMap ((restrict k₀).app A₀) (sectionPositive G (rationalPoints.map i x))
  rw [← h]
  exact DFunLike.congr_fun (H.affinePointsTarget_naturality i ((restrict k₀).app A₀)).symm _

variable (ht : TwistedTorsorStatement.{u}) (G) [IsCommMonObj G.X] [Smooth G.X.hom]
  [IsAffineHom G.X.hom]

omit [IsCommMonObj G.X] [Smooth G.X.hom] in
theorem sectionLoop_injective : Function.Injective (sectionLoop G) :=
  (integrality (k := k₀) G A₀).1.comp (sectionPositive G).injective

theorem picardLoop_surjective [IsAlgClosed K] :
    Function.Surjective (picardLoop ht (k := k₀) G A₀) := by
  intro z
  obtain ⟨x, hx⟩ := (fieldCosetComparison (k := k₀) G K (Or.inl inferInstance)).2 z
  induction x using Quotient.inductionOn with
  | _ y => exact ⟨y, hx⟩

theorem picardLoop_ker : (picardLoop ht (k := k₀) G A₀).ker = (sectionLoop G).range := by
  ext x
  rw [MonoidHom.mem_ker, eq_comm]
  change (Quotient.mk _ (ofLoop (k := k₀) G (A := A₀) 1) : Grassmannian (k := k₀) G A₀) =
    Quotient.mk _ (ofLoop (k := k₀) G (A := A₀) x) ↔ _
  rw [Quotient.eq]
  change (ofLoop (k := k₀) G (A := A₀) 1).Rel (ofLoop (k := k₀) G (A := A₀) x) ↔ _
  rw [ofLoop_rel_iff, inv_one, one_mul]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := (sectionPositive G).surjective z
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨sectionPositive G y, rfl⟩

set_option maxHeartbeats 800000 in
theorem neutralCosets : NeutralCosetsStatement.{u} := by
  intro K inst hK ht G H _ _ _ _ _ _ i hi hc
  let B := CommAlgCat.of (CommRingCat.of K) K
  have : HenselianLocalRing (PowerSeries K) := discHenselian
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  have hs : Function.Surjective (algebraMap (PowerSeries K) K) :=
    fun y => ⟨PowerSeries.C y, PowerSeries.constantCoeff_C y⟩
  obtain ⟨_, _, hfin, hr, hk, hgeneric⟩ := henselianComponents K hs G H i hi
  have hf : Function.Bijective (targetLoop i) :=
    bijective_loops i (hgeneric (LaurentSeries K) hc) B
  refine ⟨hfin, hr, hf, ?_⟩
  exact compareQuotients (rationalPoints.map i) (sectionLoop H) (sectionLoop G)
    (targetLoop i) (reductionComponent K G) (picardLoop ht H B) (picardLoop ht G B)
    ((mapGroupOfTwists ht i).app B) (sectionLoop_injective G) hf (targetLoop_sectionLoop i)
    hr hk (picardLoop_surjective H ht) (picardLoop_ker H ht)
    (picardLoop_surjective G ht) (picardLoop_ker G ht)
    (fun x => extendClass_ofLoop ht i (A := B) x)

end Langlands.GroupScheme.Loop
