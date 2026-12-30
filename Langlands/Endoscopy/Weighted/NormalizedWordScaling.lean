import Langlands.Endoscopy.Weighted.LeadingAbsoluteScaled
import Langlands.Endoscopy.Weighted.LeadingAbsoluteShift
import Langlands.Endoscopy.Weighted.FacetHyperspecialRoots
import Langlands.GroupScheme.SplitExistence.WeylWords
import Langlands.LocalField.FiniteGaloisExtensionValuation
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! # Word vectors of a chart whose simple reflections scale its root vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F Ω)) G

attribute [local instance] affineBaseChange rootsFinite

section Valuation

theorem ord_unit (a : Ωˣ) : ord (a : Ω) = (unitOrd (Additive.ofMul a) : WithTop ℝ) :=
  (coe_unitOrd (Additive.ofMul a)).symm

/-- The valuation of a nonzero element of the separable closure is rational: the element lies
in a finite Galois subextension, whose valuation takes values in `(1/n) ℤ`. -/
theorem exists_rat_unitOrd (a : Ωˣ) : ∃ q : ℚ, unitOrd (Additive.ofMul a) = (q : ℝ) := by
  classical
  have : Finite ({(a : Ω)} : Set Ω) := (Set.finite_singleton _).to_subtype
  let L := FiniteGaloisIntermediateField.adjoin F ({(a : Ω)} : Set Ω)
  have hx : (a : Ω) ∈ L.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  let z : L := ⟨a, hx⟩
  have hz : z ≠ 0 := fun h => a.ne_zero (congrArg Subtype.val h)
  obtain ⟨n, hn⟩ := LocalField.algebraicExtensionAddValuation_exists_lattice_value F L hz
  have he := LocalField.algebraicExtensionAddValuation_algHom F L Ω
    (IsScalarTower.toAlgHom F L Ω) z
  refine ⟨(n : ℚ) / (Module.finrank F L : ℚ), ?_⟩
  have h1 : ord (a : Ω) = (((n : ℝ) / Module.finrank F L : ℝ) : WithTop ℝ) := by
    rw [← hn, ← he]
    rfl
  rw [ord_unit] at h1
  rw [WithTop.coe_injective h1]
  push_cast
  ring

end Valuation

/-- A natural number invertible in the residue field is invertible in the separable closure:
the characteristic of the local field is `0` or that of its residue field. -/
theorem isUnit_natCast_separableClosure (A : FieldFrame k F) {n : ℕ} (h : IsUnit (n : k)) :
    IsUnit (n : Ω) := by
  rw [isUnit_iff_ne_zero] at h ⊢
  intro h0
  apply h
  let emb := (algebraMap F Ω).comp (FML.ringOfIntegers F).subtype
  have hemb : Function.Injective emb := (algebraMap F Ω).injective.comp Subtype.val_injective
  have h1 : (n : FML.ringOfIntegers F) = 0 := hemb (by rw [map_natCast, map_zero]; exact h0)
  have h2 := congrArg (A.residue.toRingHom.comp (IsLocalRing.residue _)) h1
  rwa [map_natCast, map_zero] at h2

/-- Rational values on the simple roots of a chart extend to a linear form on the characters. -/
theorem Chart.exists_simple_values (C : Chart R P) (q : C.p.toSplitPinning.base.support → ℚ) :
    ∃ ψ : ToralPoint D ℚ, ∀ j : C.p.toSplitPinning.base.support,
      ψ (D.datum.root (C.L.index j.1)) = q j := by
  classical
  let Q := C.p.toSplitPinning.rootDatum
  have hli : LinearIndependent ℤ (fun j : C.p.toSplitPinning.base.support => Q.root j) :=
    C.p.toSplitPinning.base.linearIndepOn_root
  let N := Submodule.span ℤ (Set.range fun j : C.p.toSplitPinning.base.support => Q.root j)
  let bN := Module.Basis.span hli
  let g : N →ₗ[ℤ] ℚ := bN.constr ℤ q
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible ℚ).extension_property N.subtype
    Subtype.val_injective g
  refine ⟨h ∘ₗ C.L.weight.toLinearMap, fun j => ?_⟩
  have e1 : C.L.weight (D.datum.root (C.L.index j.1)) = Q.root j := C.L.root j
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e1]
  have e3 : (bN j : N) = ⟨Q.root j, Submodule.subset_span ⟨j, rfl⟩⟩ := by
    apply Subtype.ext
    simp [bN, Module.Basis.span_apply]
  have e2 : h (Q.root j) = g (bN j) := by
    rw [← hh, e3]
    rfl
  rw [e2]
  exact bN.constr_basis ℤ q j

/-- Each pinned simple root vector is a nonzero multiple of the chart's root vector. -/
theorem Chart.exists_simple_factor (C : Chart R P) (j : C.p.toSplitPinning.base.support) :
    ∃ c : Ωˣ, C.p.toSplitPinning.pinning.rootVector j = (c : Ω) • C.raw (C.L.index j.1) := by
  let p := C.p.toSplitPinning
  have h1 := PinnedOrbit.finrank_rootSpace (p := p) j.1
  have hr : C.raw (C.L.index j.1) ∈ weightSpace p.inclusion (p.rootDatum.root j) := by
    have h := C.mem (C.L.index j.1)
    rwa [C.L.root] at h
  have hv := p.pinning.rootVector_mem j
  have hnz : (⟨_, hr⟩ : weightSpace p.inclusion (p.rootDatum.root j)) ≠ 0 := fun h0 =>
    C.nonzero (C.L.index j.1) (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).mp h1 ⟨_, hv⟩
  have hc' : c • C.raw (C.L.index j.1) = p.pinning.rootVector j := congrArg Subtype.val hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc'
    exact p.pinning.rootVector_ne_zero j hc'.symm
  exact ⟨Units.mk0 c hc0, hc'.symm⟩

/-- Conjugation by the simple lift of `j` moves the chart's root vector of every root `l` to a
multiple of the root vector of the reflected root. If the pinned vector of `j` is `c` times the
chart's root vector, the multiple times `c ^ ⟨l, j^∨⟩` is a unit of valuation zero. -/
def Chart.ReflectionScaling (C : Chart R P)
    (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1)) : Prop :=
  ∀ (j : C.p.toSplitPinning.base.support) (c : Ωˣ),
    C.p.toSplitPinning.pinning.rootVector j = (c : Ω) • C.raw (C.L.index j.1) →
    ∀ l : C.p.toSplitPinning.rootIndex, ∃ θ : Ωˣ,
      adjoint (extG C.G) Ω (m.simpleLift j) (C.raw (C.L.index l)) =
        (θ : Ω) • C.raw (C.L.index (C.p.toSplitPinning.rootDatum.reflectionPerm j l)) ∧
      unitOrd (Additive.ofMul (θ * c ^ C.p.toSplitPinning.rootDatum.pairing l j)) = 0

/-- Word vectors of simple lifts are multiples of the chart's root vectors, with factors of
valuation given by a linear form on the characters. -/
theorem Chart.word_scaling (C : Chart R P) (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1))
    (hK : C.ReflectionScaling m) (c : C.p.toSplitPinning.base.support → Ωˣ)
    (hc : ∀ j, C.p.toSplitPinning.pinning.rootVector j = (c j : Ω) • C.raw (C.L.index j.1))
    (ψ : characterLattice C.p.toSplitPinning.torus →ₗ[ℤ] ℝ)
    (hψ : ∀ j, unitOrd (Additive.ofMul (c j)) = ψ (C.p.toSplitPinning.rootDatum.root j))
    (w : List C.p.toSplitPinning.base.support) (j : C.p.toSplitPinning.base.support) :
    ∃ (l : C.p.toSplitPinning.rootIndex) (e : Ωˣ),
      C.p.toSplitPinning.rootDatum.root l =
        SplitExistence.weylWord C.p.toSplitPinning.rootDatum C.p.toSplitPinning.base w
          (C.p.toSplitPinning.rootDatum.root j) ∧
      adjoint (extG C.G) Ω (w.map m.simpleLift).prod (C.p.toSplitPinning.pinning.rootVector j) =
        (e : Ω) • C.raw (C.L.index l) ∧
      unitOrd (Additive.ofMul e) = ψ (C.p.toSplitPinning.rootDatum.root l) := by
  induction w with
  | nil =>
    refine ⟨j, c j, rfl, ?_, hψ j⟩
    rw [List.map_nil, List.prod_nil, map_one, Module.End.one_apply, hc j]
  | cons a w ih =>
    obtain ⟨l, e, hl, he, hv⟩ := ih
    obtain ⟨θ, hθ, hθv⟩ := hK a (c a) (hc a) l
    refine ⟨C.p.toSplitPinning.rootDatum.reflectionPerm a l, e * θ, ?_, ?_, ?_⟩
    · rw [RootPairing.root_reflectionPerm, hl, SplitExistence.weylWord_cons]
    · rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, he, map_smul, hθ,
        smul_smul, Units.val_mul]
    · rw [ofMul_mul, ofMul_zpow, map_add, map_zsmul, hψ a, zsmul_eq_mul] at hθv
      rw [ofMul_mul, map_add, hv, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_root, map_sub, map_zsmul, zsmul_eq_mul]
      linarith

/-- Words on the roots of the chart for which the word vectors are multiples of the chart's
root vectors, with valuations of the factors linear in the root. -/
theorem Chart.exists_scaled_words (C : Chart R P)
    (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1)) (hK : C.ReflectionScaling m) :
    ∃ (w : Words R) (b : w.base ≃ C.p.base.support) (_ : ∀ j, C.L.index (b j).val = j.val)
      (c : R → Ωˣ), (∀ a, (C.withMaps m).vector w b a = (c a : Ω) • C.raw a) ∧
      ∃ ψ : ToralPoint D ℚ,
        ∀ a, ord ((c a : Ωˣ) : Ω) = (((ψ (D.datum.root a) : ℚ) : ℝ) : WithTop ℝ) := by
  classical
  let p := C.p.toSplitPinning
  have : p.rootDatum.IsReduced := p.isReduced
  choose c₀ hc₀ using C.exists_simple_factor
  choose q hq using fun j => exists_rat_unitOrd (F := F) (c₀ j)
  obtain ⟨ψ, hψ⟩ := C.exists_simple_values q
  let ψR : characterLattice p.torus →ₗ[ℤ] ℝ :=
    (Rat.castHom ℝ).toAddMonoidHom.toIntLinearMap ∘ₗ ψ ∘ₗ C.L.weight.symm.toLinearMap
  have hψR (l : p.rootIndex) :
      ψR (p.rootDatum.root l) = ((ψ (D.datum.root (C.L.index l)) : ℚ) : ℝ) := by
    have e : C.L.weight.symm (p.rootDatum.root l) = D.datum.root (C.L.index l) := by
      rw [← C.L.root l, LinearEquiv.symm_apply_apply]
    simp only [ψR, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [e]
    rfl
  have hψ₀ (j : p.base.support) : unitOrd (Additive.ofMul (c₀ j)) = ψR (p.rootDatum.root j) := by
    rw [hq j, hψR, hψ j]
  choose wl st hwl using fun a : R =>
    SplitExistence.exists_weylWord_root (P := p.rootDatum) (b := p.base) (C.L.index.symm a)
  have hsc := C.word_scaling m hK c₀ hc₀ ψR hψ₀
  choose l e hl he hv using fun a : R => hsc (wl a) (st a)
  have hla (a : R) : l a = C.L.index.symm a :=
    p.rootDatum.root.injective ((hl a).trans (hwl a).symm)
  let f : p.base.support → R := fun j => C.L.index j.1
  have hf : Function.Injective f := fun j j' h => Subtype.ext (C.L.index.injective h)
  let E := Equiv.ofInjective f hf
  let w : Words R :=
    { base := Set.range f
      start := fun a => E (st a)
      word := fun a => (wl a).map E }
  refine ⟨w, E.symm, fun j => ?_, e, fun a => ?_, ψ, fun a => ?_⟩
  · change C.L.index (E.symm j).1 = j.1
    exact congrArg Subtype.val (E.apply_symm_apply j)
  · change adjoint (extG C.G) Ω (((wl a).map E).map (fun j => m.simpleLift (E.symm j))).prod
      (p.pinning.rootVector (E.symm (E (st a)))) = _
    rw [List.map_map, E.symm_apply_apply]
    have hcomp : ((fun j => m.simpleLift (E.symm j)) ∘ E) = m.simpleLift := by
      funext j
      simp
    rw [hcomp, he a, hla a, Equiv.apply_symm_apply]
  · rw [ord_unit, hv a, hla a, hψR, Equiv.apply_symm_apply]

/-- `LeadingAbsoluteStatement` for a chart whose simple reflections scale its root vectors. -/
theorem leadingAbsolute_of_reflectionScaling (hLA : LeadingAbsoluteStatement.{i,x,y,r,u})
    (C : Chart R P) (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1))
    (hK : C.ReflectionScaling m)
    (hW : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : k))
    {Z₀ X₀ : ToralPoint D B.tameField} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)}
    (hp : LeadingPair P.graded R Z₀ X₀ d Z) (v : ToralPoint D ℚ) (g : GeometricLie.Points Ω C.G)
    (hg : C.splitBound v d (adjoint C.G Ω g⁻¹ (C.expand (B.geometricPoint (Z₀ + X₀), 0)))) :
    ∃ h : GeometricLie.Points Ω C.G,
      adjoint C.G Ω h (C.expand (B.geometricPoint Z₀, 0)) = C.expand (B.geometricPoint Z₀, 0) ∧
      h⁻¹ * g ∈ C.splitStabilizer v := by
  obtain ⟨w, b, hb, c, hv, ψ, hψ⟩ := C.exists_scaled_words m hK
  exact leadingAbsolute_of_scaled hLA C m w b hb c hv ψ hψ hW hp v g hg

end Langlands.Endoscopy.Weighted.Facet
