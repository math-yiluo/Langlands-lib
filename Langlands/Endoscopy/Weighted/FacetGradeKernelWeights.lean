import Langlands.Endoscopy.Weighted.FacetGradeKernelDisplacement
import Langlands.Endoscopy.Weighted.FacetStrictLatticeBracketProof
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetRadicalProof

/-! # A rational toral vector and its adjoint eigenspaces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Displacement

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

attribute [local instance] rootsFinite affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v v' : ToralPoint D ℚ}
  {c : D.X →ₗ[ℤ] ℤ} {Z X : RationalLie.Space C.G}
  {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}

local notation "K" => SeparableClosure F
local notation "power" => Gm.powerHom (Spec (CommRingCat.of F))

/-- Rational realization of an integral direction on the character lattice. -/
def Toral (C : Chart R P) (c : D.X →ₗ[ℤ] ℤ) (Z : RationalLie.Space C.G) : Prop :=
  (GeometricLie.extend K C.G Z).val =
    C.expand ((Algebra.linearMap ℤ K).comp c, 0)

theorem exists_toral (hr : C.Realizes t) (hc : ∀ τ χ, c (t.weight τ χ) = c χ) :
    ∃ Z, Toral C c Z := by
  let T : ToralPoint D K := (Algebra.linearMap ℤ K).comp c
  have hfix (σ : Gal(K/F)) : σ • C.expand (T, 0) = C.expand (T, 0) := by
    obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
    rw [hr.tangent τ σ hτ]
    suffices changePoint (t.weight τ) (galoisValues σ) T = T by rw [this]
    apply LinearMap.ext
    intro χ
    obtain ⟨χ, rfl⟩ := (t.weight τ).surjective χ
    change σ (T ((t.weight τ).symm (t.weight τ χ))) = T (t.weight τ χ)
    rw [LinearEquiv.symm_apply_apply]
    simp [T, hc]
  exact Lie.exists_lieKernelMapLinear_eq_of_fixed F K C.G ⟨C.expand (T, 0), hfix⟩

theorem Toral.mem (hZ : Toral C c Z) (f : C.Coordinates) (v : ToralPoint D ℚ) :
    Z ∈ f.lattice v 0 := by
  rw [← f.splitBound_iff, hZ, Chart.splitBound, LinearEquiv.symm_apply_apply]
  refine ⟨fun χ => ?_, fun a => by simp⟩
  simpa using FixesRational.addValuation_intCast_nonneg (F := F) (c χ)

theorem Toral.coords_lie (hZ : Toral C c Z) (f : C.Coordinates) (X : RationalLie.Space C.G) :
    f.coords ⁅Z, X⁆ = (0, fun a : R => c (D.datum.root a) • (f.coords X).2 a) := by
  let T : ToralPoint D K := (Algebra.linearMap ℤ K).comp c
  let U := B.geometricPoint (f.coords X).1
  let z : R → K := fun a => ((f.coords X).2 a).val
  have hpart : (GeometricLie.extend K C.G X).val =
      C.expand (U, 0) + ∑ a, z a • C.root a := by
    rw [← f.spec, ← show C.expand (0, z) = ∑ a, z a • C.root a from C.roots _, ← map_add]
    simp [U, z]
  have he : (GeometricLie.extend K C.G ⁅Z, X⁆).val =
      C.expand (0, fun a : R => T (D.datum.root a) * z a) := by
    rw [show (GeometricLie.extend K C.G ⁅Z, X⁆).val =
        ⁅(GeometricLie.extend K C.G Z).val, (GeometricLie.extend K C.G X).val⁆ from
        Lie.lieKernelMapLinear_lie _ _ _, hZ, hpart, lie_add, C.lie_expand_toral_toral,
        zero_add, lie_sum]
    change _ = C.expand (0, fun a : R => T (D.datum.root a) * z a)
    rw [show C.expand (0, fun a : R => T (D.datum.root a) * z a) =
        ∑ a : R, (T (D.datum.root a) * z a) • C.root a from C.roots _]
    apply Finset.sum_congr rfl
    intro a _
    rw [lie_smul, C.lie_expand_toral_root, smul_smul, mul_comm]
  have e := C.expand.injective ((f.spec ⁅Z, X⁆).trans he)
  refine Prod.ext ?_ ?_
  · apply LinearMap.ext
    intro χ
    apply Subtype.ext
    exact (LinearMap.congr_fun (congrArg Prod.fst e) χ).trans (by simp)
  · funext a
    apply Subtype.ext
    have ha : ((f.coords ⁅Z, X⁆).2 a).val = T (D.datum.root a) * z a :=
      congrFun (congrArg Prod.snd e) a
    rw [ha]
    simp [z, T, zsmul_eq_mul]

variable {f : C.Coordinates}

theorem val_smul (P : TameGrading B) {m : ℤ} (hm : ¬ ringChar k ∣ m.natAbs)
    (x : B.tameField) : P.graded.val (m • x) = P.graded.val x := by
  have hval : P.graded.val (m.natAbs : B.tameField) = 0 := by
    apply ratToRealTop_injective
    rw [ratToRealTop_zero, ratToRealTop, P.val_eq]
    simpa using FixesRational.addValuation_natCast P hm
  rw [zsmul_eq_mul, AddValuation.map_mul]
  have hz : P.graded.val (m : B.tameField) = 0 := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa using hval
    · simpa [AddValuation.map_neg] using hval
  rw [hz, zero_add]

theorem lie_weight (hZ : Toral C c Z) (f : C.Coordinates) (hν : C.InApartment ν c)
    {m : ℤ} (hX : X ∈ weightSpace ν (power m)) :
    ⁅Z, X⁆ = m • X := by
  obtain ⟨h₀, ha⟩ := f.support_of_weight hν hX
  apply f.coords_injective
  rw [hZ.coords_lie, map_zsmul]
  refine Prod.ext ?_ ?_
  · change 0 = m • (f.coords X).1
    by_cases hm : m = 0
    · rw [hm, zero_smul]
    · rw [h₀ hm, smul_zero]
  · funext a
    change c (D.datum.root a) • (f.coords X).2 a = m • (f.coords X).2 a
    by_cases he : c (D.datum.root a) = m
    · rw [he]
    · rw [ha a he, smul_zero, smul_zero]

theorem weight_mem (f : C.Coordinates) (hν : C.InApartment ν c) {m : ℤ}
    (hX : X ∈ weightSpace ν (power m)) (hne : X ≠ 0) :
    m ∈ insert 0 (Set.range fun a : R => c (D.datum.root a)) := by
  by_contra hm
  obtain ⟨h₀, ha⟩ := f.support_of_weight hν hX
  apply hne
  apply f.coords_injective
  rw [map_zero]
  exact Prod.ext (h₀ fun he => hm (Or.inl he))
    (funext fun a => ha a fun he => hm (Or.inr ⟨a, he⟩))

/-- Coordinate lattices split over rational cocharacter weights. -/
theorem on_weights (hν : C.InApartment ν c) {d : ℚ}
    (L : AddSubgroup (RationalLie.Space C.G))
    (h : ∀ (m : ℤ) (Y : RationalLie.Space C.G), Y ∈ weightSpace ν (power m) →
      Y ∈ f.lattice v d → Y ∈ L) :
    f.lattice v d ≤ L := by
  classical
  intro X hX
  have ht : X ∈ ⨆ m : ℤ, weightSpace ν (power m) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]
    exact Submodule.mem_top
  obtain ⟨s, hs⟩ := Submodule.exists_finset_of_mem_iSup _ ht
  obtain ⟨Y, hsum⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  rw [← hsum]
  apply L.sum_mem
  intro m hm
  refine h m _ (Y m).property ?_
  have he := congrArg f.coords hsum
  rw [map_sum] at he
  have hsupp (n : ℤ) := f.support_of_weight hν (Y n).property
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · by_cases hm0 : m = 0
    · have hT := congrArg Prod.fst he
      rw [Prod.fst_sum, Finset.sum_eq_single_of_mem m hm (fun n _ hn =>
        (hsupp n).1 (hn.trans_eq hm0))] at hT
      rw [hT]
      exact hX.1 χ
    · rw [(hsupp m).1 hm0, LinearMap.zero_apply]
      exact zero_mem _
  · by_cases ha : c (D.datum.root a) = m
    · have hR := congrFun (congrArg Prod.snd he) a
      rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem m hm (fun n _ hn =>
        (hsupp n).2 a (ha.trans_ne hn.symm))] at hR
      rw [hR]
      exact hX.2 a
    · rw [(hsupp m).2 a ha]
      exact zero_mem _

theorem increase_on_weights (hν : C.InApartment ν c) {d : ℚ}
    {g : rationalPoints C.G} (h : ∀ (m : ℤ) (Y : RationalLie.Space C.G),
      Y ∈ weightSpace ν (power m) → Y ∈ f.lattice v d → g • Y - Y ∈ f.strict v d)
    (hX : X ∈ f.lattice v d) : g • X - X ∈ f.strict v d := by
  let φ : RationalLie.Space C.G →+ RationalLie.Space C.G :=
    (adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)).toAddMonoidHom -
      AddMonoidHom.id (RationalLie.Space C.G)
  exact on_weights hν ((f.strict v d).comap φ) (fun m Y => h m Y) hX

variable {w : Words W} {N : ℕ}

/-- On a weight vector only the coordinates of the same weight need checking.
For other coordinates the bracket identity gives an invertible factor. -/
theorem strict_from_same_weight (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w)
    (hr : C.Realizes t) (hv : t.Position v)
    (hν : C.InApartment ν c) (hc : SeparatesWeights R (ringChar k) c)
    (hZ : Toral C c Z) {g : rationalPoints C.G} (hg : g • Z - Z ∈ f.strict v 0)
    {d : ℚ} {m : ℤ} (hX : X ∈ weightSpace ν (power m))
    (hb : g • X ∈ f.lattice v d)
    (htor : m = 0 → ∀ χ, (d : WithTop ℚ) < P.graded.val ((f.coords (g • X - X)).1 χ))
    (hroot : ∀ a : R, c (D.datum.root a) = m →
      (rootDepth v d a : WithTop ℚ) < P.graded.val ((f.coords (g • X - X)).2 a)) :
    g • X - X ∈ f.strict v d := by
  by_cases hzero : X = 0
  · rw [hzero, rationalAdjoint_zero, sub_self]
    exact zero_mem _
  have hm := weight_mem f hν hX hzero
  have hlie := lie_weight hZ f hν hX
  have hlie' : ⁅g • Z, g • X⁆ = m • (g • X) := by
    exact (Lie.adjoint_lie F (AffineWeil.sectionsCoeffEquiv F C.G g) Z X).symm.trans
      ((congrArg (adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)) hlie).trans
        (map_zsmul _ _ _))
  let Y := g • X - X
  have he : ⁅Z, Y⁆ - m • Y = -⁅g • Z - Z, g • X⁆ := by
    dsimp only [Y]
    rw [lie_sub, sub_lie, hlie, hlie', smul_sub]
    abel
  have hs : ⁅Z, Y⁆ - m • Y ∈ f.strict v d := by
    rw [he]
    exact (f.strict v d).neg_mem
      (strictLatticeBracket hp hn hC hr hv f d _ _ hg hb)
  rw [f.mem_strict, map_sub, hZ.coords_lie, map_zsmul] at hs
  refine (f.mem_strict _ _ _).mpr ⟨fun χ => ?_, fun a => ?_⟩
  · by_cases hm0 : m = 0
    · exact htor hm0 χ
    have hq := hs.1 χ
    change (d : WithTop ℚ) < P.graded.val (0 - m • (f.coords Y).1 χ) at hq
    rw [← zero_smul ℤ ((f.coords Y).1 χ), ← sub_smul,
      val_smul P (hc 0 (Or.inl rfl) m hm (Ne.symm hm0))] at hq
    exact hq
  · by_cases ha : c (D.datum.root a) = m
    · exact hroot a ha
    have hq := hs.2 a
    change (rootDepth v d a : WithTop ℚ) <
      P.graded.val (c (D.datum.root a) • (f.coords Y).2 a - m • (f.coords Y).2 a) at hq
    rw [← sub_smul, val_smul P (hc _ (Or.inr ⟨a, rfl⟩) m hm ha)] at hq
    exact hq

/-- Within the kernel at the displaced position the toral displacement
detects membership in the kernel at the initial position. -/
theorem toral_detects (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w)
    (hr : C.Realizes t) (hv : t.Position v) (hv' : t.Position v')
    (hν : C.InApartment ν c) (hc : SeparatesWeights R (ringChar k) c)
    (hZ : Toral C c Z) {δ : ℚ}
    (hstep : ∀ a : R, v' (D.datum.root a) - v (D.datum.root a) = δ * c (D.datum.root a))
    {g : rationalPoints C.G} (hfix : g ∈ C.fixer v)
    (hg : g ∈ f.gradeKernel (fun d => hr.leading_range d hv' f)) :
    g ∈ f.gradeKernel (fun d => hr.leading_range d hv f) ↔ g • Z - Z ∈ f.strict v 0 := by
  rw [mem_iff]
  refine ⟨fun h => h.2 _ _ (hZ.mem f v), fun h => ⟨hfix, fun d U hU => ?_⟩⟩
  refine increase_on_weights hν (fun m X hX hb => ?_) hU
  have hdepth (a : R) (ha : c (D.datum.root a) = m) :
      rootDepth v' (d + δ * m) a = rootDepth v d a := by
    unfold rootDepth
    rw [← ha, ← hstep]
    ring
  obtain ⟨htor, hroot⟩ := f.support_of_weight hν hX
  have hb' : X ∈ f.lattice v' (d + δ * m) := by
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · by_cases hm : m = 0
      · simpa [hm] using hb.1 χ
      · rw [htor hm, LinearMap.zero_apply]
        exact zero_mem _
    · by_cases ha : c (D.datum.root a) = m
      · rw [hdepth a ha]
        exact hb.2 a
      · rw [hroot a ha]
        exact zero_mem _
  have hs := ((mem_iff _ _).mp hg).2 _ _ hb'
  refine strict_from_same_weight hp hn hC hr hv hν hc hZ h hX
    (f.smul_mem_lattice hfix hb) (fun hm χ => ?_) (fun a ha => ?_)
  · simpa [hm] using hs.1 χ
  · simpa only [hdepth a ha] using hs.2 a

end Langlands.Endoscopy.Weighted.Facet.Displacement
