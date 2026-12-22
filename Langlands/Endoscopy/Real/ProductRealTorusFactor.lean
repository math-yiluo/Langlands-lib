import Langlands.Endoscopy.Real.ProductRealTorusImage
import Langlands.Endoscopy.Real.RealTorusProof
import Langlands.Endoscopy.Real.RealTorusLiftProof
import Langlands.Endoscopy.Real.RealDiscreteDiscriminantProof
import Langlands.Endoscopy.Real.RealOddBlocksProof
import Langlands.Endoscopy.Real.OrthogonalBlockExistenceProof
import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerProof

/-! # Factorization of stable orthogonal sections through compact torus cocycles -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.TorusCocycle

open Parameter Weil.Archimedean EvenOrthogonal

variable {s : Shape} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {f : EllipticLift m χ} {c : TorusCocycle s} {β : LRep .archimedean RealWeil s.NO}
  {hn : s.NO = 2 * (m + 1)}

/-- Conjugacy of the given section to the elliptic composition by a dual element. -/
def Factors (c : TorusCocycle s) (hn : s.NO = 2 * (m + 1)) (f : EllipticLift m χ)
    (φ : OrthogonalSection m χ) : Prop :=
  ∃ g : dual m, ∀ w, SemidirectProduct.inl g * φ.val w =
    f (c.elliptic (chamberOrder hn) w) * SemidirectProduct.inl g

private theorem standard_ext {u v : dual m ⋊[EvenOrthogonal.twist m χ] RealWeil}
    (hr : u.right = v.right) (he : standard m χ u = standard m χ v) : u = v := by
  change u.left.val * component m (1 : ℂˣ) (χ u.right) =
    v.left.val * component m (1 : ℂˣ) (χ v.right) at he
  rw [hr] at he
  exact SemidirectProduct.ext (Subtype.ext (mul_right_cancel he)) hr

theorem factors_iff_full (hf : IsEllipticLift f) : c.Factors hn f φ ↔
    ∃ g : dual m, ∀ w, g.val * φ.toFull w = (c.composed hn hf).toFull w * g.val := by
  have hi (g : dual m) : standard m χ (SemidirectProduct.inl g) = g.val := by
    change g.val * component m (1 : ℂˣ) (χ 1) = g.val
    rw [map_one, map_one, mul_one]
  apply exists_congr
  intro g
  apply forall_congr'
  intro w
  constructor
  · intro h
    have he := congrArg (standard m χ) h
    rw [map_mul, map_mul, hi] at he
    exact he
  · intro h
    apply standard_ext
    · have hr : (φ.val w).right = w := DFunLike.congr_fun φ.property w
      simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul,
        mul_one, hr, hf.1]
      rfl
    · rw [map_mul, map_mul, hi]
      exact h

theorem Factors.image (h : c.Factors hn f φ) (hf : IsEllipticLift f) :
    IsOrthogonalImage φ.toFull c.lift := by
  obtain ⟨g,hg⟩ := (factors_iff_full hf).mp h
  exact (c.composed_image hn hf).transport g.val hg

theorem Factors.class_eq (h : c.Factors hn f φ) (hf : IsEllipticLift f)
    (hβ : IsOrthogonalImage φ.toFull β) : lClassOf c.lift = lClassOf β :=
  (h.image hf).class_eq hβ

theorem factors_iff_class (c : TorusCocycle s) (hf : IsEllipticLift f)
    (hβ : IsOrthogonalImage φ.toFull β) {k : Fin m → ℕ} (ht : HasRealTorus φ.toFull k) :
    c.Factors hβ.degree f φ ↔ lClassOf c.lift = lClassOf β := by
  refine ⟨fun h => h.class_eq hf hβ, fun he => (factors_iff_full hf).mpr ?_⟩
  exact hβ.conjugate (c.composed_image hβ.degree hf) ht he.symm

theorem stable_weights (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) :
    ∃! k : Fin m → ℕ, StrictAnti k ∧ (∀ i, 0 < k i) ∧ HasRealTorus φ.toFull k :=
  realTorus.of_stable orthogonalBlockExistence commutingSemisimplicity realOddBlocks
    orthogonalBlockCentralizer φ hφ hfin hs

theorem exists_ellipticLift (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) :
    ∃ f : EllipticLift m χ, IsEllipticLift f ∧ Function.Injective f ∧
      ∀ x, (f (ellipticOuter m x)).left = dualAction m (-1) (f x).left := by
  obtain ⟨_,⟨D⟩⟩ := (orthogonalBlockExistence.realWeil orthogonalSection
    commutingSemisimplicity φ hφ).mp hfin
  exact realTorusLift m χ (realDiscreteDiscriminant φ D)

theorem factors_iff_class_of_stable (c : TorusCocycle s) (hf : IsEllipticLift f)
    (hβ : IsOrthogonalImage φ.toFull β) (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) :
    c.Factors hβ.degree f φ ↔ lClassOf c.lift = lClassOf β := by
  obtain ⟨_,⟨_,_,ht⟩,_⟩ := stable_weights hφ hfin hs
  exact c.factors_iff_class hf hβ ht

universe u

theorem factors_iff_spectrum (c : TorusCocycle s) (hf : IsEllipticLift f)
    (hβ : IsOrthogonalImage φ.toFull β) (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) (hs : φ.Stable)
    {D : RealData.{u} s} {x : RealSum} {l : s.I → ℕ}
    {α : LRep .archimedean RealWeil (2 * (s.NS / 2))}
    (hx : Discrete D x l) (ha : AngularFactors s x α β) :
    c.Factors hβ.degree f φ ↔
      ∃ e : Cartan.Index s → ℤ, c.Cohomologous (ofWeights e) ∧ SignedSpectrum x e := by
  rw [c.factors_iff_class_of_stable hf hβ hφ hfin hs, c.lift_class_iff hx ha]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.TorusCocycle
