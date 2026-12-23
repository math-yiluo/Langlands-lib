import Langlands.Endoscopy.Rigid.GerbeStatement
import Langlands.Cohomology.Profinite.CrossedHomomorphisms
import Langlands.Endoscopy.Rigid.GerbeCocycles

/-! # Finiteness of crossed homomorphisms and differences of classes with equal invariant

Two inputs to the uniqueness of the canonical extension of `Γ` by `u` (Kaletha, *Rigid inner
forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.2):

* when `A` and `H¹(G, A)` are finite, the locally constant crossed homomorphisms `G → A` form a
  finite set: two of them with the same class differ by `g ↦ g · a - a` for some `a : A`;
* if `inv` is additive, the pointwise quotient of `2`-cochains representing classes of invariant
  `q` and `q'` represents a class of invariant `q - q'`;
* `GerbeCocycles` gives characteristic zero for the fields in `IsLocalInvariant`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local CategoryTheory

universe u

section CrossedHom

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If `A` and `H¹(G, A)` are finite, there are finitely many locally constant crossed
homomorphisms `G → A`. -/
theorem finite_crossedHom_of_finite_cohomology (A : Rep.{u} k G) [IsSmoothRep A] [Finite A]
    [Finite (cohomology A 1)] :
    Finite {f : G → A // IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + A.ρ g (f h)} := by
  classical
  let Z := {f : G → A // IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + A.ρ g (f h)}
  have hz : ∀ f : Z, ∃ z : cocycles A 1,
      ∀ g : G, (((cochains A).iCycles 1).hom z).1 (fun _ => g) = f.1 g :=
    fun f => exists_cocycles_one_of_crossedHom A f.1 f.2.1 f.2.2
  choose z hz using hz
  let φ : Z → cohomology A 1 := fun f => (cohomologyπ A 1).hom (z f)
  have : Nonempty Z := ⟨⟨fun _ => 0, IsLocallyConstant.const 0, fun g h => by simp⟩⟩
  let rep : cohomology A 1 → Z := Function.invFun φ
  have hrep : ∀ f, φ (rep (φ f)) = φ f := fun f => Function.invFun_eq ⟨f, rfl⟩
  have ha : ∀ f : Z, ∃ a : A, ∀ g : G, f.1 g - (rep (φ f)).1 g = A.ρ g a - a := fun f => by
    have h0 : (cohomologyπ A 1).hom (z f - z (rep (φ f))) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 (hrep f).symm
    obtain ⟨a, ha⟩ := (cohomologyπ_one_eq_zero_iff A _).1 h0
    refine ⟨a, fun g => ?_⟩
    rw [← ha g, map_sub, ← hz f g, ← hz (rep (φ f)) g]
    rfl
  choose a ha using ha
  refine Finite.of_injective (fun f => (φ f, a f)) fun f f' hff => ?_
  simp only [Prod.mk.injEq] at hff
  refine Subtype.ext (funext fun g => ?_)
  have h1 := ha f g
  have h2 := ha f' g
  rw [show rep (φ f) = rep (φ f') from congrArg rep hff.1, hff.2] at h1
  exact sub_left_inj.1 (h1.trans h2.symm)

end CrossedHom

section Invariant

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- For an additive `inv`, if `f` and `f'` represent classes of invariants `q` and `q'`, then
`f / f'` represents a class of invariant `q - q'`. -/
theorem HasInvariant.mul_inv {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : ∀ x y, inv (x - y) = inv x - inv y)
    {f f' : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q q' : RationalModIntegers}
    (hf : HasInvariant inv f q) (hf' : HasInvariant inv f' q') :
    HasInvariant inv (fun σ τ => f σ τ * (f' σ τ)⁻¹) (q - q') := by
  obtain ⟨c, hc, rfl⟩ := hf
  obtain ⟨c', hc', rfl⟩ := hf'
  refine ⟨c - c', funext fun v => ?_, by rw [map_sub, hinv]⟩
  have e : cocycleFunction (unitsModule F K) (c - c') v =
      cocycleFunction (unitsModule F K) c v - cocycleFunction (unitsModule F K) c' v := by
    unfold cocycleFunction
    rw [map_sub]
    rfl
  rw [e, hc, hc']
  simp only [ofMul_mul, ofMul_inv]
  exact sub_eq_add_neg _ _

end Invariant

end Langlands.Endoscopy.Rigid
