import Langlands.Stabilization.Geometric.RegularOrbitLevels
import Langlands.Stabilization.Geometric.LeviRegularFactors
import Langlands.Stabilization.Geometric.UnipotentOriginalTests

/-! # Agreement on regular classes with a joint infinite block -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V S : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

namespace RegularOrbit

variable (δ : ζ.RegularStableClass V)

abbrev FinitePart := ∀ i : {i : V // i.val.isRight}, ↥(factors δ i.val)
abbrev InfinitePart := ∀ i : {i : V // ¬ i.val.isRight}, ↥(factors δ i.val)

def splitPlaces : Box δ ≃ FinitePart δ × InfinitePart δ :=
  Equiv.piEquivPiSubtypeProd (fun i : V => i.val.isRight) (fun i => ↥(factors δ i))

/-- Admissibility of a tuple is unchanged on replacing all finite
coordinates by other ordinary classes in the same stable factors. -/
theorem admissible_of_infinite (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {p q : Box δ} (hq : Admissible δ q)
    (he : (splitPlaces δ p).2 = (splitPlaces δ q).2) : Admissible δ p := by
  obtain ⟨c,x,y,hx,hy,hxy⟩ := (compatible_iff hV δ q).mpr hq
  obtain ⟨z,hz⟩ := choose_point δ p
  let t := fun i : V => if i.val.isRight then atPlace i z else atPlace i x
  let u : M.Points V := ⟨fun i => (t i).1,fun i => (t i).2⟩
  refine (compatible_iff hV δ p).mp ⟨c,u,y,?_,hy,Eq.trans ?_ hxy⟩
  · intro i
    change t i ∈ (p i).val
    by_cases hi : i.val.isRight
    · simpa only [t,ite_eq_left hi] using hz i
    · have h : p i = q i := congrFun he ⟨i,hi⟩
      rw [h]
      simpa only [t,ite_eq_right hi] using hx i
  · funext i
    rcases i with ⟨w|w,hw⟩
    · rfl
    · exact (M.finite_index_subsingleton w).elim _ _

/-- Retain exactly the simultaneous infinite patterns which occur. -/
abbrev InfinitePatterns :=
  ↥(Set.range (fun p : LeviMeasuredPlaces.FactorChoice.Allowed δ => (splitPlaces δ p.val).2))

abbrev Patterns := FinitePart δ × InfinitePatterns δ

def allowedEquiv (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    LeviMeasuredPlaces.FactorChoice.Allowed δ ≃ Patterns δ where
  toFun p := ⟨(splitPlaces δ p.val).1,⟨(splitPlaces δ p.val).2,p,rfl⟩⟩
  invFun a := ⟨(splitPlaces δ).symm (a.1,a.2.val),by
    obtain ⟨q,hq⟩ := a.2.property
    apply admissible_of_infinite δ hV q.property
    rw [(splitPlaces δ).apply_symm_apply]
    exact hq.symm⟩
  left_inv p := Subtype.ext ((splitPlaces δ).symm_apply_apply p.val)
  right_inv a := by
    have he := (splitPlaces δ).apply_symm_apply (a.1,a.2.val)
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    apply Prod.ext
    · exact h₁
    · exact Subtype.ext h₂

def patternsEquiv (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    ↥δ.orbits ≃ Patterns δ := (factorEquiv δ hV).trans (allowedEquiv δ hV)

def values (D : DistributionBasis ζ V T) : T.space →ₗ[ℂ] (Patterns δ → ℂ) :=
  LinearMap.pi fun p => D.invariant (D.orbital ((patternsEquiv δ T.arch).symm p).val)

theorem sum_values (f : T.space) :
    ∑ p, values δ D f p = D.regularStableSum δ f := by
  rw [DistributionBasis.regularStableSum,LinearMap.sum_apply,← Finset.sum_attach δ.orbits,
    Finset.attach_eq_univ]
  exact Fintype.sum_equiv (patternsEquiv δ T.arch).symm _ _ (fun _ => rfl)

open GeometricTests LeviMeasuredPlaces

theorem measured_value {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    (A : L.FactorChoice δ) (N : D.RegularNormalization) (frame : HaarFrame.{0})
    (p : FactorChoice.Allowed δ) (f : L.fullSpace) (hf : L.restrictHeight f ∈ T.space) :
    values δ D ⟨_,hf⟩ (allowedEquiv δ T.arch p) =
      (A.ratio N p : ℂ)⁻¹ * L.fullIntegral (A.indices p.val) f := by
  rw [values,LinearMap.pi_apply,patternsEquiv,Equiv.symm_trans_apply,
    (allowedEquiv δ T.arch).symm_apply_apply]
  refine (A.coordinate N frame p (L.restrictHeight.rangeRestrict f) hf).symm.trans ?_
  exact congrArg ((A.ratio N p : ℂ)⁻¹ * ·)
    (L.heightIntegral_restrict T.arch (A.argument T.arch p) f)

/-- Local arrays on the ordinary orbits of a fixed regular stable class.
The infinite array need not split over the infinite places. -/
structure Factors where
  finite : ∀ i : {i : V // i.val.isRight}, ↥(factors δ i.val) → ℂ
  joint : InfinitePatterns δ → ℂ

namespace Factors

variable {δ} (a b : Factors δ)

def product (p : Patterns δ) : ℂ := (∏ i, a.finite i (p.1 i)) * a.joint p.2

theorem sum_product : ∑ p, a.product p = (∏ i, ∑ x, a.finite i x) * ∑ y, a.joint y := by
  rw [Fintype.sum_prod_type, Fintype.prod_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ =>
    (Finset.mul_sum Finset.univ a.joint (∏ i, a.finite i (x i))).symm

/-- Changes of local normalization may cancel only in the global product. -/
def Match : Prop :=
  ∃ (r : {i : V // i.val.isRight} → ℂˣ) (s : ℂˣ),
    (∏ i, r i) * s = 1 ∧
    (∀ i, ∑ x, a.finite i x = (r i : ℂ) * ∑ x, b.finite i x) ∧
    ∑ y, a.joint y = (s : ℂ) * ∑ y, b.joint y

theorem Match.sum_eq {a b : Factors δ} (h : a.Match b) :
    ∑ p, a.product p = ∑ p, b.product p := by
  obtain ⟨r,s,hr,hf,hi⟩ := h
  have he : (∏ i, (r i : ℂ)) * (s : ℂ) = 1 := by
    rw [← Units.coe_prod,← Units.val_mul,hr,Units.val_one]
  rw [sum_product,sum_product,hi,Finset.prod_congr rfl (fun i _ => hf i),
    Finset.prod_mul_distrib,mul_mul_mul_comm,he,one_mul]

end Factors

def differences : Submodule ℂ (Patterns δ → ℂ) :=
  Submodule.span ℂ {z | ∃ a b : Factors δ, a.Match b ∧ z = a.product - b.product}

theorem sum_zero {z : Patterns δ → ℂ} (h : z ∈ differences δ) : ∑ p, z p = 0 := by
  unfold differences at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,b,hab,rfl⟩ := hz
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,hab.sum_eq,sub_self]
  | zero => simp
  | add _ _ _ _ hx hy => simp only [Pi.add_apply,Finset.sum_add_distrib,hx,hy,zero_add]
  | smul c _ _ hx => simp only [Pi.smul_apply,← Finset.smul_sum,hx,smul_zero]

theorem null_of_differences (N : D.RegularNormalization) {f g : T.space}
    (h : ∀ δ, values δ D f - values δ D g ∈ differences δ) : f - g ∈ D.stablyNull := by
  rw [N.kernel,D.mem_regularStableKernel]
  intro δ
  rw [← sum_values,map_sub]
  exact sum_zero δ (h δ)

end RegularOrbit

namespace StableLeviLabel.OriginalTest

variable [DecidableEq (Place F)] {a b : StableLeviLabel.{0,0,0,0} F S}
    {s : a.OriginalTest V} {t : b.OriginalTest V}

theorem agree_of_regular {c : Presentation V S} (P : s.data.TensorChange c)
    (Q : t.data.TensorChange c) (N : c.D.RegularNormalization)
    (h : ∀ δ, RegularOrbit.values δ c.D (P.old.test s.test) -
      RegularOrbit.values δ c.D (Q.old.test t.test) ∈ RegularOrbit.differences δ) :
    s.Agree t :=
  ⟨c,P,Q,RegularOrbit.null_of_differences N h⟩

end StableLeviLabel.OriginalTest
end Langlands.Stabilization.Geometric
