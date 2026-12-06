import Langlands.Geometry.Building.TorusRestrictedDepthTransport
import Langlands.GroupScheme.Torus.SplitPartGaloisCharacter
import Langlands.GroupScheme.Reductive.RootDatumGaloisRoots
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery

/-! # Coefficient conjugation and torus restriction over a normal intermediate field -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Geometry.Building

variable {k K E : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {S : CommGroupScheme (Spec (CommRingCat.of K))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "b" => algebraBaseMap K E
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "TE" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k E)) T
local notation "SE" => Functor.obj (CommGroupScheme.baseChange b) S
local notation "GK" => baseChanged k K G
local notation "GE" => baseChanged k E G
local notation "aE" => characterLattice.baseChange b S
local notation "act" => characterLattice.galoisRepresentation k E T
local notation "ext" => relativeRationalExtend k K E G

/-- Invariance under coefficient conjugation on split characters `a` and `a'`
when a character of the containing torus over the intermediate field and its
conjugate restrict to `n • a` and `n • a'` for the same positive integer `n`. -/
def RootFunctionFamily.IsFixedOnRestrictedCharacters (s : S ⟶ TK)
    (φ : RootFunctionFamily S GK) : Prop :=
  ∀ (σ : K ≃ₐ[k] K) (c : characterLattice TK) (n : ℕ) (a a' : characterLattice S),
    0 < n → s ≫ c = n • a →
    s ≫ characterLattice.galoisRepresentation k K T σ c = n • a' →
    ∀ g : rationalPoints GK, φ a' (rationalConjugate k K G σ g) = φ a g

variable [Normal k K] [IsGalois K E] [Fintype (E ≃ₐ[K] E)]
  [IsAffineHom T.X.hom] [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {i : T.toGrp ⟶ G}

local notation "j" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k E)) i

private instance affineUpper : IsAffineHom (GE).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k E))
  infer_instance

private instance smoothUpper : Smooth (GE).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom (algebraBaseMap k E))
  infer_instance

private instance affineGround : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

variable [Mono (CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap k E)) i).hom.hom.left]

/-- If the torus-then-field restriction of a split upper family is invariant
on the characters detected by the containing torus, the restriction is unchanged
when the upper family is conjugated. -/
theorem torusRelativeRestrictedRootFunctionFamily_galois_eq
    {s : S ⟶ TK} (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    (hT : IsSplitTorus (TE).toGrp) (hE : RelativeRoot.HasOppositeFactorPairs j)
    {φ : RootFunctionFamily TE GE} (hφ : IsRootDatumValuation j φ)
    (σ : E ≃ₐ[k] E) (hψ : IsRootDatumValuation j (RootFunctionFamily.galoisAction k E T G σ φ))
    {φK : RootFunctionFamily S GK} (hfixed : φK.IsFixedOnRestrictedCharacters (T := T) s)
    (hmatch : ∀ a g, torusRestrictedRootFunctionFamily
      (hs.1.1.baseChange b) hT hE hφ (torusTowerMap (E := E) s) (aE a) (ext g) = φK a g)
    (a : characterLattice S) (g : rationalPoints GK) :
    torusRestrictedRootFunctionFamily (hs.1.1.baseChange b) hT hE hψ
        (torusTowerMap (E := E) s) (aE a) (ext g) =
      torusRestrictedRootFunctionFamily (hs.1.1.baseChange b) hT hE hφ
        (torusTowerMap (E := E) s) (aE a) (ext g) := by
  let f := torusTowerMap (E := E) s
  have hS : IsSplitTorus (SE).toGrp := hs.1.1.baseChange b
  obtain ⟨a₀, hmulInv, hnonzero, c, n, hn, hc, hc'⟩ :=
    hs.exists_galois_character_pair hT σ⁻¹ a
  let g₀ := rationalConjugate k K G ((σ⁻¹).restrictNormal K) g
  have hg : rationalConjugate k E G σ (ext g₀) = ext g := by
    dsimp only [g₀]
    rw [relativeRationalExtend_rationalConjugate, ← rationalConjugate_mul,
      mul_inv_cancel, rationalConjugate_one]
  have hmul (χ : characterLattice TE) (m : ℕ) :
      f ≫ χ = m • aE a₀ ↔ f ≫ act σ χ = m • aE a := by
    simpa only [Representation.inv_self_apply] using (hmulInv (act σ χ) m).symm
  have hmulOne (χ : characterLattice TE) : f ≫ χ = aE a₀ ↔ f ≫ act σ χ = aE a := by
    simpa only [one_nsmul] using hmul χ 1
  have hroot (χ : characterLattice TE) : χ ∈ relativeRoots j ↔ act σ χ ∈ relativeRoots j :=
    (mem_roots_galois_iff k E i σ χ).symm
  have hnonzeroE (x : characterLattice S) : aE x ≠ 0 ↔ x ≠ 0 := by
    apply not_congr
    rw [← map_zero aE, (hs.1.1.characterLattice_baseChange_bijective b S).injective.eq_iff]
  have hroot' :
      aE a₀ ∈ relativeRoots (CommGroupScheme.groupHom f ≫ j) ↔
        aE a ∈ relativeRoots (CommGroupScheme.groupHom f ≫ j) := by
    simp only [relativeRoots_eq_roots, mem_roots_comp_iff hT hS, hnonzeroE]
    refine and_congr hnonzero.symm ⟨?_, ?_⟩
    · rintro ⟨χ, hχ, heq⟩
      exact ⟨act σ χ, (hroot χ).mp hχ, (hmulOne χ).mp heq⟩
    · rintro ⟨χ', hχ', heq⟩
      obtain ⟨χ, rfl⟩ := (characterLattice.galoisEquiv k E T σ).surjective χ'
      exact ⟨χ, (hroot χ).mpr hχ', (hmulOne χ).mpr heq⟩
  have hdepth (r : ℝ) :
      ext g₀ ∈ torusRestrictedRootDepthSubgroup hφ f (aE a₀) r ↔
        ext g ∈ torusRestrictedRootDepthSubgroup hψ f (aE a) r := by
    rw [← hg, ← torusRestrictedRootDepthSubgroup_map hφ hψ f f (aE a₀) (aE a)
      (characterLattice.galoisEquiv k E T σ).toEquiv (rationalConjugate k E G σ)
      hroot hmul (rationalConjugate_mem_rootFiltration_iff k E i σ φ) r]
    exact (Subgroup.mem_map_iff_mem (rationalConjugate k E G σ).injective).symm
  have hval := torusRestrictedRootFunctionFamily_eq_of_depths_iff
    hS hT hE hφ hS hT hE hψ f f (aE a₀) (aE a) (ext g₀) (ext g) hroot' hdepth
  rw [← hval, hmatch a₀ g₀, hmatch a g]
  exact hfixed ((σ⁻¹).restrictNormal K) c n a a₀ hn hc hc' g

end Langlands.Geometry.Building
