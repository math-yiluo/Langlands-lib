import Langlands.Correspondence.Laumon.ProPCoverComparisonProof
import Langlands.Correspondence.Laumon.TameExtendOverOrigin
import Langlands.Correspondence.Laumon.ProPCoverComparisonReduction
import Langlands.Correspondence.Laumon.AffineEtaleFundamentalGroupCohomologyProof
import Langlands.Correspondence.Laumon.FreeProPComparisonProof
import Langlands.Correspondence.Laumon.ArtinSchreierComparisonProof
import Langlands.Correspondence.Laumon.ArtinSchreierLaurentPolynomialProof

/-!
# The image of the local monodromy above a Kummer and constant-extension level

Let `k` be a finite field of characteristic `p`, `k'` a finite separable extension, `n ≥ 1` an
integer invertible in `k'`, `e` an end and `q = kummerConstantMap k k' n e : 𝔾_m,k' → 𝔾_m,k`.
The punctured formal neighbourhood `Spec k'((u))` of the point at infinity of `𝔾_m,k'` maps to
`𝔾_m,k'` (`laurentLoc k'`) and, through `q`, to the punctured end trait of `𝔾_m,k` at `e`.

The main theorem (`exists_gmLocalMonodromy_of_actRel_pullbackPathHom`) is the surjectivity half
of the comparison of Katz (1986), Main Theorem (1.4.1), p. 76, above such a level: if a cover
`E` of `𝔾_m,k` is tame at `e.opposite` and `q^* E` has `p`-group monodromy, every element of the
image of `π₁(𝔾_m,k')` in `π₁(𝔾_m,k)` acts on the fibre of `E` as the local monodromy at `e` of an
element of the Galois group of the end field. It combines the extension over the origin
(`Langlands.Correspondence.Laumon.TameExtendOverOrigin`) with the comparison of covers with
`p`-group monodromy of `Spec k'[X]` and `Spec k'((u))` of Katz, Proposition (1.4.2), p. 79
(`ArtinSchreierCoverComparisonStatement`, which follows from four comparisons proved in the
Library by `artinSchreierCoverComparison_of_comparisons`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois
  Polynomial

namespace AlgebraicGeometry.Scheme.FiniteEtale

section Identity

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s s' : Spec (.of Ω) ⟶ Y}

omit [IsSepClosed Ω] in
/-- Equal geometric points, in the form used by the relation along the identity. -/
theorem eq_specMap_id_comp (h : s = s') :
    s' = Spec.map (CommRingCat.ofHom (RingHom.id Ω)) ≫ s := by
  rw [specMap_ofHom_id, Category.id_comp, h]

end Identity

end AlgebraicGeometry.Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

open Scheme.FiniteEtale

section Laurent

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]

/-- **The fundamental group of `Spec R((T⁻¹))` surjects onto the `p`-group monodromy of covers of
`Spec R[T]`.** Let `p` be a prime, `R` a ring with connected spectrum in which `p` vanishes, `x`
a geometric point of `Spec R((T⁻¹))` and `f : Spec R((T⁻¹)) → Spec R[T]` the map induced by
`artinSchreierLaurentHom R`. For a finite étale cover `Z` of `Spec R[T]` with `p`-group
monodromy at `x ≫ f`, every automorphism of the fibre functor at `x ≫ f` acts on the fibre of
`Z` as the image of an automorphism of the fibre functor at `x`. -/
theorem exists_pullbackPathHom_artinSchreierLaurent_mem_fiberKernel (hR : (p : R) = 0)
    (hconn : ConnectedSpace (Spec (.of R))) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of (LaurentSeries R))) (Z : (Spec (.of R[X])).FiniteEtale)
    (hZ : HasPGroupMonodromy p (x ≫ Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom R))) Z)
    (τ : Aut (fiber (x ≫ Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom R))))) :
    ∃ g : Aut (fiber x),
      τ⁻¹ * pullbackPathHom (Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom R))) x g ∈
        fiberKernel (fiber (x ≫ Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom R)))) Z := by
  obtain ⟨-, -, hAS⟩ := artinSchreierCoverComparison p R hR hconn
  obtain ⟨⟨φ, hφ, hφmk⟩, -⟩ := hAS Ω x
  obtain ⟨a, ha⟩ := hφ.2 (QuotientGroup.mk τ)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  refine ⟨g, (mem_fiberKernel_iff _).mpr fun w => ?_⟩
  rw [hφmk] at ha
  rw [mul_smul, smul_eq_of_mk_eq p hZ ha w, inv_smul_smul]

end Laurent

section Level

variable (k' : Type u) [Field k']

/-- The map `Spec k'((u)) → 𝔾_m,k' → Spec k'[X]` is the spectrum of
`artinSchreierLaurentHom k'`. -/
theorem laurentLoc_comp_gmToSpecPolynomial :
    laurentLoc k' ≫ gmToSpecPolynomial k' =
      Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom k')) :=
  laurentLoc_ι_isoSpecPolynomial_hom k'

variable (p : ℕ) [Fact p.Prime]

/-- **Covers of `𝔾_m` extending to the affine line with `p`-group monodromy.** Let `p` be a
prime, `k'` a field in which `p` vanishes, `x̄ = laurentPoint k'` the geometric point of
`Spec k'((u))` and `y = x̄ ≫ laurentLoc k'` its image in `𝔾_m,k'`. If a finite étale cover `Z` of `Spec k'[X]` has
`p`-group monodromy at the image of `y`, then every automorphism `h` of the fibre functor at `y`
acts on the fibre of the restriction of `Z` to `𝔾_m,k'` as the image of an automorphism of the
fibre functor at `x̄`. -/
theorem exists_pullbackPathHom_laurentLoc_mem_fiberKernel (hp : (p : k') = 0)
    (Z : (Spec (.of k'[X])).FiniteEtale)
    (hZ : HasPGroupMonodromy p ((laurentPoint k' ≫ laurentLoc k') ≫ gmToSpecPolynomial k') Z)
    (h : Aut (fiber (laurentPoint k' ≫ laurentLoc k'))) :
    ∃ g : Aut (fiber (laurentPoint k')),
      h⁻¹ * pullbackPathHom (laurentLoc k') (laurentPoint k') g ∈
        fiberKernel (fiber (laurentPoint k' ≫ laurentLoc k'))
          ((Scheme.FiniteEtale.pullback (gmToSpecPolynomial k')).obj Z) := by
  have hconn : ConnectedSpace (Spec (.of k')) := inferInstance
  have := (artinSchreierCoverComparison p k' hp hconn).1
  have hpt : (laurentPoint k' ≫ laurentLoc k') ≫ gmToSpecPolynomial k' =
      laurentPoint k' ≫ Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom k')) := by
    rw [Category.assoc, laurentLoc_comp_gmToSpecPolynomial]
  obtain ⟨τ', hτ'⟩ := ActRel.exists_of_eq hpt
    (pullbackPathHom (gmToSpecPolynomial k') (laurentPoint k' ≫ laurentLoc k') h)
  obtain ⟨g, hg⟩ := exists_pullbackPathHom_artinSchreierLaurent_mem_fiberKernel p k' hp hconn
    (laurentPoint k') Z (hasPGroupMonodromy_of_hasPGroupMonodromy _ p _ hZ) τ'
  refine ⟨g, ?_⟩
  have h1 := actRel_pullbackPathHom_comp (laurentLoc k') (gmToSpecPolynomial k')
    (laurentPoint k') g
  have h2 := actRel_pullbackPathHom_of_eq (laurentLoc_comp_gmToSpecPolynomial k')
    (laurentPoint k') g
  have h12 := ActRel.id_trans (Category.assoc _ _ _).symm h1 h2
  have rel := (hτ'.inv (eq_specMap_id_comp hpt)).mul h12
  rw [mem_fiberKernel_pullback_iff, map_mul, map_inv]
  exact (rel.mem_fiberKernel_iff (eq_specMap_id_comp hpt) Z).mpr hg

end Level

section Galois

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) [NeZero n] (e : FourierEnd)

/-- Let `k'` be a field with an algebra structure over a field `k`, `n ≥ 1` and
`ψ = endClosureLaurentMap k k' n : Ω̄ → k'((u))^alg` the chosen extension of the end field
homomorphism `j = endKummerMap k k' n`. Every automorphism `g` of the fibre functor at the
geometric point `x̄ = laurentPoint k'` of `Spec k'((u))` has image in the fundamental group of
`Spec (endField k)` related along `ψ` to the action of an element of the Galois group of the end
field. -/
theorem exists_actRel_fieldGaloisToAut_pullbackPathHom (g : Aut (fiber (laurentPoint k'))) :
    ∃ σ : Gal(endGenericClosure k/endField k),
      ActRel (endClosureLaurentMap k k' n)
        (fieldGaloisToAut (endField k) (endGenericClosure k) σ)
        (pullbackPathHom (Spec.map (CommRingCat.ofHom (endKummerMap k k' n)))
          (laurentPoint k') g) := by
  obtain ⟨b, hb⟩ := ActRel.exists_left (endClosureLaurentMap k k' n)
    (fieldGeometricPoint (endField k) (endGenericClosure k))
    (laurentPoint_comp_specMap_endKummerMap k k' n)
    (pullbackPathHom (Spec.map (CommRingCat.ofHom (endKummerMap k k' n))) (laurentPoint k') g)
  obtain ⟨σ, rfl⟩ :=
    (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).bijective.2 b
  exact ⟨σ, hb⟩

/-- **From the punctured end to `𝔾_m`.** With `ψ` and `j` as above, let `σ` be an element of the
Galois group of the end field and `g` an automorphism of the fibre functor at `x̄` whose image in
the fundamental group of `Spec (endField k)` is related along `ψ` to the action of `σ`. Then the
image of `g` in the fundamental group of `𝔾_m,k` at
`(x̄ ≫ laurentLoc k') ≫ kummerConstantMap k k' n e` is related along `ψ` to the local monodromy
of `σ` at `e`. -/
theorem actRel_gmLocalMonodromy_of_actRel_fieldGaloisToAut
    (σ : Gal(endGenericClosure k/endField k)) (g : Aut (fiber (laurentPoint k')))
    (hb : ActRel (endClosureLaurentMap k k' n)
      (fieldGaloisToAut (endField k) (endGenericClosure k) σ)
      (pullbackPathHom (Spec.map (CommRingCat.ofHom (endKummerMap k k' n)))
        (laurentPoint k') g)) :
    ActRel (endClosureLaurentMap k k' n) (gmLocalMonodromy k e σ)
      (pullbackPathHom (kummerConstantMap k k' n e) (laurentPoint k' ≫ laurentLoc k')
        (pullbackPathHom (laurentLoc k') (laurentPoint k') g)) := by
  have hx := laurentPoint_comp_specMap_endKummerMap k k' n
  have h3 : ActRel (endClosureLaurentMap k k' n) (gmLocalMonodromy k e σ)
      (pullbackPathHom (puncturedEndToGm k e)
        (laurentPoint k' ≫ Spec.map (CommRingCat.ofHom (endKummerMap k k' n)))
        (pullbackPathHom (Spec.map (CommRingCat.ofHom (endKummerMap k k' n)))
          (laurentPoint k') g)) :=
    ActRel.pullbackPathHom (puncturedEndToGm k e) hx hb
  have h4 := actRel_pullbackPathHom_comp (Spec.map (CommRingCat.ofHom (endKummerMap k k' n)))
    (puncturedEndToGm k e) (laurentPoint k') g
  have h5 := actRel_pullbackPathHom_of_eq (laurentLoc_comp_kummerConstantMap k k' n e)
    (laurentPoint k') g
  have h6 := actRel_pullbackPathHom_comp (laurentLoc k') (kummerConstantMap k k' n e)
    (laurentPoint k') g
  have ht₁ : (laurentPoint k' ≫ Spec.map (CommRingCat.ofHom (endKummerMap k k' n))) ≫
      puncturedEndToGm k e =
      Spec.map (CommRingCat.ofHom (endClosureLaurentMap k k' n)) ≫ gmEndPoint k e := by
    rw [hx, Category.assoc]
  have ht₂ : laurentPoint k' ≫ Spec.map (CommRingCat.ofHom (endKummerMap k k' n)) ≫
      puncturedEndToGm k e =
      Spec.map (CommRingCat.ofHom (endClosureLaurentMap k k' n)) ≫ gmEndPoint k e := by
    rw [← Category.assoc, ht₁]
  have ht₃ : laurentPoint k' ≫ laurentLoc k' ≫ kummerConstantMap k k' n e =
      Spec.map (CommRingCat.ofHom (endClosureLaurentMap k k' n)) ≫ gmEndPoint k e := by
    rw [laurentLoc_comp_kummerConstantMap, ht₂]
  exact ((h3.trans_id ht₁ h4).trans_id ht₂ h5.symm).trans_id ht₃ h6.symm

/-- **The fundamental group of `Spec k'((u))` maps to the local monodromy.** Let `k'` be a
field with an algebra structure over a field `k`, `n ≥ 1` and
`ψ = endClosureLaurentMap k k' n : Ω̄ → k'((u))^alg` the chosen extension of the end field
homomorphism `endKummerMap k k' n`. For every automorphism `g` of the fibre functor at the
geometric point `x̄ = laurentPoint k'` of `Spec k'((u))` there is an element `σ` of the Galois
group of the end field whose local monodromy at `e` is related along `ψ` to the image of `g` in
the fundamental group of `𝔾_m,k` at `(x̄ ≫ laurentLoc k') ≫ kummerConstantMap k k' n e`. -/
theorem exists_actRel_gmLocalMonodromy_pullbackPathHom_laurentLoc
    (g : Aut (fiber (laurentPoint k'))) :
    ∃ σ : Gal(endGenericClosure k/endField k),
      ActRel (endClosureLaurentMap k k' n) (gmLocalMonodromy k e σ)
        (pullbackPathHom (kummerConstantMap k k' n e) (laurentPoint k' ≫ laurentLoc k')
          (pullbackPathHom (laurentLoc k') (laurentPoint k') g)) := by
  obtain ⟨σ, hσ⟩ := exists_actRel_fieldGaloisToAut_pullbackPathHom k k' n g
  exact ⟨σ, actRel_gmLocalMonodromy_of_actRel_fieldGaloisToAut k k' n e σ g hσ⟩

end Galois

section Image

variable (k : Type u) [Field k] [Finite k] (k' : Type u) [Field k'] [Algebra k k'] (n : ℕ)
  [NeZero n] (e : FourierEnd) [NeZero (n : k')] [Module.Finite k k'] [Algebra.IsSeparable k k']

/-- **The image of the local monodromy above a Kummer and constant-extension level.** Let `k` be
a finite field of characteristic `p`, `k'` a finite separable extension, `n ≥ 1` an integer not
zero in `k'`, `e` an end, `q = kummerConstantMap k k' n e` and `y` the image in `𝔾_m,k'` of the
geometric point `laurentPoint k'` of `Spec k'((u))`. Let `E` be a finite étale cover of `𝔾_m,k`,
tame at `e.opposite`, whose inverse image `q^* E` has `p`-group monodromy at `y`. Then for every
automorphism `h` of the fibre functor at `y` there is an element `σ` of the Galois group of the
end field such that every automorphism `g` of the fibre functor at `gmEndPoint k e` related to
the image of `h` in `π₁(𝔾_m,k, y ≫ q)` along `endClosureLaurentMap k k' n` acts on the fibre of
`E` as the local monodromy of `σ` at `e`: `g⁻¹ * gmLocalMonodromy k e σ` acts trivially on that
fibre. -/
theorem exists_gmLocalMonodromy_of_actRel_pullbackPathHom
    (E : (gmOpen k : Scheme.{u}).FiniteEtale) (hE : IsTameCoverAt k e.opposite E)
    (hp : HasPGroupMonodromy (ringChar k) (laurentPoint k' ≫ laurentLoc k')
      ((Scheme.FiniteEtale.pullback (kummerConstantMap k k' n e)).obj E))
    (h : Aut (fiber (laurentPoint k' ≫ laurentLoc k'))) :
    ∃ σ : Gal(endGenericClosure k/endField k), ∀ g : Aut (fiber (gmEndPoint k e)),
      ActRel (endClosureLaurentMap k k' n) g
        (pullbackPathHom (kummerConstantMap k k' n e) (laurentPoint k' ≫ laurentLoc k') h) →
      g⁻¹ * gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) E := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have hchar : ((ringChar k : ℕ) : k') = 0 := by
    rw [← map_natCast (algebraMap k k'), CharP.cast_eq_zero, map_zero]
  obtain ⟨Z, hZp, hker⟩ := exists_hasPGroupMonodromy_fiberKernel_pullback_eq k k' n e E hE
    (laurentPoint k' ≫ laurentLoc k') hp
  obtain ⟨g₁, hg₁⟩ := exists_pullbackPathHom_laurentLoc_mem_fiberKernel k' (ringChar k) hchar Z
    hZp h
  rw [hker, mem_fiberKernel_pullback_iff, map_mul, map_inv] at hg₁
  obtain ⟨σ, hσ⟩ := exists_actRel_gmLocalMonodromy_pullbackPathHom_laurentLoc k k' n e g₁
  refine ⟨σ, fun g hg => ?_⟩
  have hs := laurentPoint_comp_laurentLoc_comp_kummerConstantMap k k' n e
  exact (((hg.inv hs).mul hσ).mem_fiberKernel_iff hs E).mpr hg₁

end Image

end Langlands.Henniart.Laumon
