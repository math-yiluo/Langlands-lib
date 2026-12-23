import Langlands.Endoscopy.Classification.StandardDegree
import Langlands.Endoscopy.Parameter.GlobalGL
import Langlands.Endoscopy.Parameter.TemperedSpecialization

/-! # The bounded and Langlands loci in the enlarged parameter space -/

noncomputable section
namespace Langlands.Endoscopy
open Parameter Parameter.LocalKind Parameter.GlobalGL
universe u

namespace Parameter.GlobalGL
variable {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W] {n : ℕ}

abbrev plusClassOf (P : PlusRep k W n) : PlusClass k W n := Quotient.mk _ P

def forgetBound (P : ARep k W n) : PlusRep k W n := ⟨P.val,P.property.1⟩

def inflate (P : LRep k W n) : PlusRep k W n :=
  ⟨inflateHom P.val,P.property.1,P.property.2.1,P.property.2.2.inflateHom⟩

def restrict (P : PlusRep k W n) : LRep k W n :=
  ⟨restrictHom P.val,P.property.1,P.property.2.1,P.property.2.2.restrictHom⟩

def forgetBoundClass : AClass k W n ↪ PlusClass k W n where
  toFun := Quotient.map forgetBound (fun _ _ h => h)
  inj' := by
    rintro ⟨P⟩ ⟨Q⟩ h
    obtain ⟨T,hT⟩ := Quotient.exact h
    exact Quotient.sound ⟨T,hT⟩

def inflateClass : LClass k W n ↪ PlusClass k W n where
  toFun := Quotient.map inflate (by
    rintro P Q ⟨T,hT⟩
    exact ⟨T,fun z => hT z.1⟩)
  inj' := by
    rintro ⟨P⟩ ⟨Q⟩ h
    obtain ⟨T,hT⟩ := Quotient.exact h
    exact Quotient.sound ⟨T,fun z => hT (z,1)⟩

/-- A bounded Weil image is a property of the class even in the enlarged space. -/
def WeilBounded (x : PlusClass k W n) : Prop :=
  ∃ P, plusClassOf P = x ∧ BoundedOnWeil (aWeil P.val)

/-- Triviality of the Arthur factor imposes no bound on the Weil part. -/
def ArthurTrivial (x : PlusClass k W n) : Prop :=
  ∃ P, plusClassOf P = x ∧ ∀ a, P.val (1,a) = 1

theorem weilBounded_iff (P : PlusRep k W n) :
    WeilBounded (plusClassOf P) ↔ BoundedOnWeil (aWeil P.val) := by
  refine ⟨?_,fun h => ⟨P,rfl,h⟩⟩
  rintro ⟨Q,e,hQ⟩
  obtain ⟨T,hT⟩ : ∃ T : ComplexGL n, ∀ z, T * Q.val z = P.val z * T := Quotient.exact e
  have hc : Continuous (fun x : ComplexGL n => T * x * T⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h := IsCompact.image hQ hc
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨w,rfl⟩
  refine ⟨aWeil Q.val w,subset_closure ⟨w,rfl⟩,?_⟩
  simp only [aWeil,hT,mul_inv_cancel_right]

theorem arthurTrivial_iff (P : PlusRep k W n) :
    ArthurTrivial (plusClassOf P) ↔ ∀ a, P.val (1,a) = 1 := by
  refine ⟨?_,fun h => ⟨P,rfl,h⟩⟩
  rintro ⟨Q,e,hQ⟩ a
  obtain ⟨T,hT⟩ : ∃ T : ComplexGL n, ∀ z, T * Q.val z = P.val z * T := Quotient.exact e
  apply mul_right_cancel (b := T)
  rw [← hT,hQ,mul_one,one_mul]

theorem inflate_restrict (P : PlusRep k W n) (h : ArthurTrivial (plusClassOf P)) :
    inflate (restrict P) = P := by
  apply Subtype.ext
  apply MonoidHom.ext
  rintro ⟨z,a⟩
  change P.val (z,1) = P.val (z,a)
  rw [show (z,a) = (z,(1 : SL₂)) * (1,a) by simp, map_mul,
    (arthurTrivial_iff P).mp h a,mul_one]

theorem temperedL_iff (x : LClass k W n) :
    TemperedLClass x ↔ WeilBounded (inflateClass x) := by
  constructor
  · rintro ⟨P,rfl,hP⟩
    exact ⟨inflate P,rfl,hP⟩
  · induction x using Quotient.inductionOn with
    | _ P => exact fun h => ⟨P,rfl,(weilBounded_iff (inflate P)).mp h⟩

theorem temperedA_iff (x : AClass k W n) :
    TemperedAClass x ↔ ArthurTrivial (forgetBoundClass x) := by
  constructor
  · rintro ⟨P,rfl,hP⟩
    exact ⟨forgetBound P,rfl,hP⟩
  · induction x using Quotient.inductionOn with
    | _ P => exact fun h => ⟨P,rfl,(arthurTrivial_iff (forgetBound P)).mp h⟩

end Parameter.GlobalGL

namespace Classification.Index
variable {W : Type u} [Group W] [TopologicalSpace W] (G : Index (Quadratic W))

/-- Unrestricted Weil growth, with the same classical sign and determinant tests. -/
abbrev PlusParam :=
  {ψ : PlusClass nonarchimedean G.Weil G.degree // ∃ P, plusClassOf P = ψ ∧ G.Fits P.val}

/-- Ordinary Langlands data in standard coordinates. The sign and determinant
are tested with the Arthur coordinate acting trivially. -/
abbrev LanglandsParam :=
  {φ : LClass nonarchimedean G.Weil G.degree // ∃ P, lClassOf P = φ ∧ G.Fits (inflateHom P.val)}

def boundedInclusion : G.Param ↪ G.PlusParam where
  toFun x := ⟨forgetBoundClass x.val,by
    obtain ⟨P,hP,h⟩ := x.property
    exact ⟨forgetBound P,congrArg forgetBoundClass hP,h⟩⟩
  inj' _ _ e := Subtype.ext (forgetBoundClass.injective (congrArg Subtype.val e))

def langlandsInclusion : G.LanglandsParam ↪ G.PlusParam where
  toFun x := ⟨inflateClass x.val,by
    obtain ⟨P,hP,h⟩ := x.property
    exact ⟨inflate P,congrArg inflateClass hP,h⟩⟩
  inj' _ _ e := Subtype.ext (inflateClass.injective (congrArg Subtype.val e))

theorem bounded_range (x : G.PlusParam) :
    x ∈ Set.range G.boundedInclusion ↔ WeilBounded x.val := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨P,hP,_⟩ := y.property
    exact ⟨forgetBound P,congrArg forgetBoundClass hP,P.property.2⟩
  · intro h
    obtain ⟨P,hP,hf⟩ := x.property
    have hb := (weilBounded_iff P).mp (hP.symm ▸ h)
    let Q : ARep nonarchimedean G.Weil G.degree := ⟨P.val,P.property,hb⟩
    exact ⟨⟨aClassOf Q,Q,rfl,hf⟩,Subtype.ext hP⟩

theorem langlands_range (x : G.PlusParam) :
    x ∈ Set.range G.langlandsInclusion ↔ ArthurTrivial x.val := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨P,hP,_⟩ := y.property
    exact ⟨inflate P,congrArg inflateClass hP,fun _ => map_one P.val⟩
  · intro h
    obtain ⟨P,hP,hf⟩ := x.property
    have he := inflate_restrict P (hP.symm ▸ h)
    have hfit : G.Fits (inflate (restrict P)).val := he.symm ▸ hf
    exact ⟨⟨lClassOf (restrict P),restrict P,rfl,hfit⟩,
      Subtype.ext ((congrArg plusClassOf he).trans hP)⟩

theorem bounded_is_langlands (ψ : G.Param) :
    G.boundedInclusion ψ ∈ Set.range G.langlandsInclusion ↔ G.Tempered ψ :=
  (G.langlands_range _).trans (temperedA_iff ψ.val).symm

theorem langlands_is_bounded (φ : G.LanglandsParam) :
    G.langlandsInclusion φ ∈ Set.range G.boundedInclusion ↔ TemperedLClass φ.val :=
  (G.bounded_range _).trans (temperedL_iff φ.val).symm

/-- The two descriptions of tempered parameters agree over the enlarged space. -/
def temperedEquiv : {ψ : G.Param // G.Tempered ψ} ≃
    {φ : G.LanglandsParam // TemperedLClass φ.val} where
  toFun ψ := by
    let h := (G.bounded_is_langlands ψ.val).mpr ψ.property
    exact ⟨h.choose,(G.langlands_is_bounded _).mp ⟨ψ.val,h.choose_spec.symm⟩⟩
  invFun φ := by
    let h := (G.langlands_is_bounded φ.val).mpr φ.property
    exact ⟨h.choose,(G.bounded_is_langlands _).mp ⟨φ.val,h.choose_spec.symm⟩⟩
  left_inv ψ := by
    apply Subtype.ext
    apply G.boundedInclusion.injective
    let h := (G.bounded_is_langlands ψ.val).mpr ψ.property
    exact (Exists.choose_spec (show G.langlandsInclusion h.choose ∈
      Set.range G.boundedInclusion from ⟨ψ.val,h.choose_spec.symm⟩)).trans h.choose_spec
  right_inv φ := by
    apply Subtype.ext
    apply G.langlandsInclusion.injective
    let h := (G.langlands_is_bounded φ.val).mpr φ.property
    exact (Exists.choose_spec (show G.boundedInclusion h.choose ∈
      Set.range G.langlandsInclusion from ⟨φ.val,h.choose_spec.symm⟩)).trans h.choose_spec

theorem temperedEquiv_commutes (ψ : {ψ : G.Param // G.Tempered ψ}) :
    G.langlandsInclusion (G.temperedEquiv ψ).val = G.boundedInclusion ψ.val :=
  ((G.bounded_is_langlands ψ.val).mpr ψ.property).choose_spec

end Classification.Index
end Langlands.Endoscopy
