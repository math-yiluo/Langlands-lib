import Langlands.Endoscopy.Weighted.RowReflectionTest
import Langlands.Endoscopy.Weighted.DiagramAlignedSections

/-! # First-root directions in the placed reflection tests -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {K : Type} [Field K] {ε : D'.X →+ Additive Kˣ} (hc : HasDiagramCentralizerRoots C ε)
  {s : D.Y →+ Additive ℂˣ} (hf : HasDiagramFirstRoots C ε s)

/-- Send a first root to the indivisible direction of its barred root. -/
def firstDirection (hb : T.θ.indexEquiv '' D.simple = D.simple)
    (hc : HasDiagramCentralizerRoots C ε) (i : A.I) : Roots C :=
  C.centralizerIndex hb hc (C.barredIndex i)

include hb hc in
theorem firstDirection_eq {i : A.I} {r : Roots C} : C.firstDirection hb hc i = r ↔
    C.Direction (D'.datum.root (C.firstIndex i)) r := by
  have hd : C.Direction (D'.datum.root (C.firstIndex i)) (C.firstDirection hb hc i) := by
    obtain ⟨n,hn,he⟩ := C.first_onRay i
    rcases (C.centralizerIndex_eq hb hc (j := C.barredIndex i)
      (r := C.firstDirection hb hc i)).mp rfl with ha|ha
    · exact ⟨n,hn,fun y => by rw [he,ha]⟩
    · exact ⟨n * 2,mul_pos hn (by decide),fun y => by rw [he,ha,mul_assoc]⟩
  exact ⟨fun h => h ▸ hd, C.direction_unique hb hd⟩

include hb in
theorem first_direction {o : DiagramRootOrbit C} {χ : D'.X} (ho : o.First ε s χ) :
    C.Direction χ ⟨_,o.α,o.indivisible,rfl⟩ := by
  let r : Roots C := ⟨_,o.α,o.indivisible,rfl⟩
  have h : C.Direction o.χ r := by
    rw [← C.norm_eq_of_over hb (r := r) (Or.inl rfl) o.norm]
    exact C.norm_direction hb r
  rcases ho with ⟨_,rfl,_⟩|⟨_,_,rfl,_⟩
  · exact h
  · exact h.nsmul (by decide)

include hb in
theorem first_signs {o : DiagramRootOrbit C} {r : Roots C}
    (hr : diagramRestriction C o.α = r.val) (e : PinnedArgument.Row)
    (he : e.multiple ↔ C.multiple r) :
    (∃ χ, o.First ε s χ) ↔ e.ReflectionCase (C.normValue hb ε r) (C.dualValue hb s r) := by
  have hχ := C.norm_eq_of_over hb (r := r) (Or.inl hr) o.norm
  have hm := he.trans (C.multiple_iff hr)
  unfold PinnedArgument.Row.ReflectionCase normValue DiagramRootOrbit.First
  rw [C.dualValue_eq hb s hr,hχ,hm]
  simp only [← Units.val_inj (a := (ε o.χ).toMul), Units.val_one, Units.val_neg]
  constructor
  · rintro ⟨_,⟨h₁,_,⟨_,h₂⟩ | ⟨h,h₂⟩⟩ | ⟨h,h₂,_,h₁ | h₁⟩⟩
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr (Or.inl ⟨h,h₁,h₂⟩)
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr (Or.inr ⟨h,h₁,h₂⟩)
  · rintro (⟨h₁,h₂⟩ | ⟨h,h₁,h₂⟩ | ⟨h,h₁,h₂⟩)
    · by_cases h : o.Multipliable
      · exact ⟨_,Or.inr ⟨h,h₂,rfl,Or.inl h₁⟩⟩
      · exact ⟨_,Or.inl ⟨h₁,rfl,Or.inl ⟨h,h₂⟩⟩⟩
    · exact ⟨_,Or.inl ⟨h₁,rfl,Or.inr ⟨h,h₂⟩⟩⟩
    · exact ⟨_,Or.inr ⟨h,h₂,rfl,Or.inr h₁⟩⟩

include hb hc hf in
theorem firstDirection_range (r : Roots C) (e : PinnedArgument.Row)
    (he : e.multiple ↔ C.multiple r) :
    r ∈ Set.range (C.firstDirection hb hc) ↔
      e.ReflectionCase (C.normValue hb ε r) (C.dualValue hb s r) := by
  constructor
  · rintro ⟨i,hi⟩
    have hχ : D'.datum.root (C.firstIndex i) ∈ Set.range D'.datum.root := ⟨_,rfl⟩
    rw [hf] at hχ
    obtain ⟨o,ho⟩ := hχ
    have h := C.direction_unique hb (C.first_direction hb ho) ((C.firstDirection_eq hb hc).mp hi)
    exact (C.first_signs hb (o := o) (r := r) (congrArg Subtype.val h) e he).mp ⟨_,ho⟩
  · intro h
    obtain ⟨χ,hχ⟩ := (C.first_signs hb (C.orbitAt_val hb r) e he).mpr h
    have hm : χ ∈ Set.range D'.datum.root := by rw [hf]; exact ⟨_,hχ⟩
    obtain ⟨j,rfl⟩ := hm
    obtain ⟨i,rfl⟩ := C.firstIndex.surjective j
    refine ⟨i,(C.firstDirection_eq hb hc).mpr ?_⟩
    have h : (⟨_,(C.orbitAt hb r).α,(C.orbitAt hb r).indivisible,rfl⟩ : Roots C) = r :=
      Subtype.ext (C.orbitAt_val hb r)
    exact h ▸ C.first_direction hb hχ

end Langlands.Endoscopy.Weighted.DiagramAmbient

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p}
  {H₀ H₁ : Type*} [Group H₀] [Group H₁] [MulDistribMulAction W H₀] [MulDistribMulAction W H₁]
  {ρ : H₀ →* H₁} {Z₀ : WeilTorus Y ρ}
  (b : R.CorootSystem hp reg Q q.s Z₀.representative)

variable (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y Z₀.representative) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  [CharZero Ω] (ε : rationalPoints S.toGrp)
  {J J' Y' : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J]
  [MulAction Gal(Ω/F) Y'] {B₀ : TwistedSpace J' Y'} {π : J →* J'} (t : PinnedTorus X B₀ π)
  {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀]
  [MulAction Gal(Ω/F) Y₀] [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀]
  {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀} [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀]
  (l : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Gal(Ω/F) A₀ →* ℂˣ) {L₀ : ℂˣ}
  (i : OrbitEmbedding (l.orbit χ L₀) t)
  {J₁ J₂ Y₁ : Type*} [Group J₁] [Group J₂] [MulDistribMulAction Λ J₁]
  {B₁ : TwistedSpace J₂ Y₁} {π₁ : J₁ →* J₂} {T₁ : TwistedCoordinates Z B₁ π₁}
  (A₁ : Normalizers T₁) {J₃ J₄ : Type*} [Group J₃] [Group J₄] [MulDistribMulAction Λ J₃]
  (π₂ : J₃ →* J₄)


variable {Dg ε t l χ i A₁ π₂}
  (x : Dg.GeometricWords ε t l χ i A₁) (z : Dg.DualWords ε π₂)

open SignedAction.Words RootSigns Adjacent

variable [Fintype D.I] (hb : T.θ.indexEquiv '' D.simple = D.simple) (ha : a.Lifts)
  (hv : r.HasValues ε t.ν) {ε₀ : D'.X →+ Additive Ωˣ} (hc : HasDiagramCentralizerRoots C ε₀)
  (hf : HasDiagramFirstRoots C ε₀ q.s) (j : a.Pos)
  (hx : c.root j.val x.v = C.normValue hb ε₀ j.val)
  (hz : c'.root j.val z.v = C.dualValue hb q.s j.val ∨
    c'.root j.val z.v = (C.dualValue hb q.s j.val)⁻¹)

include ha hv hf hx hz in
theorem GeometricWords.first_iff :
    (∃ ψ, (Dg.rowOrbit j).First (R.point ε) q.s ψ) ↔ j.val ∈ Set.range (C.firstDirection hb hc) := by
  rw [← x.reflectionCase z hv j, C.firstDirection_range hb hc hf _ _ (Dg.rows_multiple ε hb ha j)]
  change (Dg.rows ε j).ReflectionCase (c.root j.val x.v) (c'.root j.val z.v) ↔ _
  rw [hx]
  rcases hz with hz|hz
  · rw [hz]
  · rw [hz]
    simp [PinnedArgument.Row.ReflectionCase,inv_eq_iff_eq_inv]

variable {x z j} {h : Λ}

/-- Form the reflection direction from a root of the first group and the
two chamber sections with the prescribed point evaluations. -/
def Direction.ofFirst (i₀ : A.I) (hi : C.firstDirection hb hc i₀ = j.val) (ch : a.Pos → Bool)
    (u₀ : x.word.ChamberWords ch) (v₀ : z.word.ChamberWords ch) : Direction x z h where
  index := j
  chamber := ch
  first := (x.first_iff z hb ha hv hc hf j hx hz).mpr ⟨i₀,hi⟩
  geom := u₀
  dual := v₀

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
