import Langlands.AbelianScheme.StrictHenselianSemiabelianEchelonTwoStatement
import Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateStatement
import Langlands.AbelianScheme.StrictHenselianToricPartRankStatement
import Langlands.AbelianScheme.SplitSemiabelianTateRankStatement
import Langlands.AbelianScheme.Tate.InvariantRationalPairingStatement
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.NeronTorusRank
import Langlands.GroupScheme.KernelPresentation
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Langlands.CommutativeAlgebra.StrictlyHenselianKummerUnits
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Inertia of echelon two from semiabelian reduction, assuming its ingredients

`StrictHenselianSemiabelianEchelonTwoReductionStatement` says that the comparison of inertia
invariants with the Tate module of the special identity component
(`StrictHenselianInertiaInvariantTateStatement`), an invariant nondegenerate pairing on the
rational Tate module (`Tate.PrimeAdic.InvariantRationalPairingStatement`), the rank form of the
inclusion of the toric part in the orthogonality theorem
(`StrictHenselianToricPartRankStatement`) and the Tate rank of a semiabelian variety
(`SplitSemiabelianTateRankStatement`) imply the Galois criterion of semistable reduction in
the direction from semiabelian reduction to inertia of echelon two
(`StrictHenselianSemiabelianEchelonTwoStatement`), at the same universe. The module proves
it. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Langlands.GroupScheme
open Langlands.AlgebraicGeometry.FiniteEtale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

section LinearAlgebra

variable {K V I : Type*}

/-- For a family of linear automorphisms preserving a bilinear form, the fixed vectors are
orthogonal to the augmentation submodule `Σ_g (g - 1) V`. -/
theorem fixed_le_orthogonal_augmentation [CommRing K] [AddCommGroup V] [Module K V]
    (ρ : I → V ≃ₗ[K] V) (β : LinearMap.BilinForm K V)
    (hinv : ∀ g x y, β (ρ g x) (ρ g y) = β x y) :
    (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)) ≤
      β.orthogonal (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)) := by
  intro m hm
  rw [Submodule.mem_iInf] at hm
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  have hle : (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)) ≤ LinearMap.ker (β.flip m) := by
    refine iSup_le fun g => ?_
    rintro _ ⟨x, rfl⟩
    have hg : ρ g m = m := by
      have := hm g
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_coe, Module.End.one_apply,
        sub_eq_zero] at this
      exact this
    have h := hinv g x m
    rw [hg] at h
    rw [LinearMap.mem_ker]
    change β (((ρ g).toLinearMap - 1) x) m = 0
    rw [LinearMap.sub_apply, LinearEquiv.coe_coe, Module.End.one_apply, map_sub,
      LinearMap.sub_apply, h, sub_self]
  intro n hn
  have := hle hn
  rw [LinearMap.mem_ker] at this
  exact this

/-- The numerical heart of SGA 7 IX 3.5 (i) ⇒ (iv): for a nondegenerate invariant form on a
space of dimension `2 d`, if the fixed part has dimension `2 d - μ` and meets the augmentation
submodule in dimension at least `μ`, then `(g - 1) (h - 1) = 0` for all `g` and `h`. -/
theorem echelonTwo_of_finrank [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : I → V ≃ₗ[K] V) (β : LinearMap.BilinForm K V) (hβ : β.Nondegenerate)
    (hinv : ∀ g x y, β (ρ g x) (ρ g y) = β x y) (d μ : ℕ)
    (hV : Module.finrank K V = 2 * d)
    (hfix : Module.finrank K (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1) : Submodule K V) + μ =
      2 * d)
    (htor : μ ≤ Module.finrank K
        ((⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)) ⊓
          (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)) : Submodule K V))
    (g h : I) : ((ρ g).toLinearMap - 1) * ((ρ h).toLinearMap - 1) = 0 := by
  have horth := Submodule.finrank_mono (fixed_le_orthogonal_augmentation ρ β hinv)
  rw [LinearMap.BilinForm.finrank_orthogonal hβ] at horth
  have hle := Submodule.finrank_le (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1))
  have haug : (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)) ≤
      ⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1) := by
    rw [← inf_eq_right]
    exact Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  apply LinearMap.ext
  intro x
  have hx : ((ρ h).toLinearMap - 1) x ∈ ⨆ g, LinearMap.range ((ρ g).toLinearMap - 1) :=
    Submodule.mem_iSup_of_mem h ⟨x, rfl⟩
  have := (Submodule.mem_iInf _).mp (haug hx) g
  rw [LinearMap.mem_ker] at this
  rw [Module.End.mul_apply, this, LinearMap.zero_apply]

end LinearAlgebra

/-- SGA 7 I, Exposé IX, Proposition 3.5, (i) ⇒ (iv), over a strictly Henselian trait, follows
from the comparison of inertia invariants with the Tate module of the special identity
component, an invariant nondegenerate pairing on the rational Tate module, the rank form of
the inclusion of the toric part in the orthogonality theorem and the Tate rank of a
semiabelian variety. -/
def StrictHenselianSemiabelianEchelonTwoReductionStatement : Prop :=
  StrictHenselianInertiaInvariantTateStatement.{u} →
    Tate.PrimeAdic.InvariantRationalPairingStatement.{u} →
      StrictHenselianToricPartRankStatement.{u} →
        SplitSemiabelianTateRankStatement.{u} →
          StrictHenselianSemiabelianEchelonTwoStatement.{u}

/-- Proof of `StrictHenselianSemiabelianEchelonTwoReductionStatement`. With `d = dim A` and
`μ` the rank of the torus of the special identity component `J`, the fixed part `V` of the
rational Tate module has dimension `dim V_ℓ(J) = 2 d - μ`, so the augmentation submodule,
which is orthogonal to `V` for the invariant pairing, has dimension at most `μ`. It meets `V`
in dimension at least `μ`, hence lies in `V`. -/
theorem strictHenselianSemiabelianEchelonTwoReduction :
    StrictHenselianSemiabelianEchelonTwoReductionStatement.{u} := by
  intro hFix hPair hTor hRank W L _ _ _ _ _ _ _ _ A N ℓ _ hℓ hss Ω _ _ s hu g h
  obtain ⟨J, i, hi, ⟨P⟩⟩ := hss
  let k := AlgebraicClosure (ResidueField W)
  let G := N.geometricSpecialFibre
  -- Dimension of `J`.
  obtain ⟨d, hA⟩ := exists_hasRelativeDimension_of_field A
  have : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left := hi.isOpenImmersion
  have hGd : SmoothOfRelativeDimension d G.X.hom :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension d)
      N.group.X.hom (geometricSpecialPoint W) (N.smoothOfRelativeDimension hA)
  have hJd : SmoothOfRelativeDimension d J.X.hom := by
    rw [← Over.w (CommGroupScheme.groupHom i).hom.hom]
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d)
        ((CommGroupScheme.groupHom i).hom.hom.left ≫ G.X.hom))
  have hℓk : (ℓ : k) ≠ 0 := by
    simpa using (hℓ.map ((algebraMap (ResidueField W) k).comp (residue W))).ne_zero
  obtain ⟨-, hJrank⟩ := hRank k ℓ hℓk J d hJd P
  -- The torus of `J` inside the geometric special fibre.
  let t : splitTorus.commGroupScheme (Spec (.of k)) (ULift.{u} (Fin P.torusRank)) ⟶ G :=
    P.torusIso.hom ≫ CommGroupScheme.kernelι P.quotientMap ≫ i
  have ht : Mono (CommGroupScheme.hom t) := by
    have : IsIso (CommGroupScheme.hom P.torusIso.hom) :=
      ((Grp.forget (Over (Spec (.of k)))) ⋙ Over.forget _).map_isIso
        (CommGroupScheme.groupIso P.torusIso).hom
    have : IsImmersion (CommGroupScheme.hom (CommGroupScheme.kernelι P.quotientMap)) :=
      GroupScheme.kernelι_isImmersion (CommGroupScheme.groupHom P.quotientMap)
    have : IsOpenImmersion (CommGroupScheme.hom i) := hi.isOpenImmersion
    change Mono (CommGroupScheme.hom P.torusIso.hom ≫
      CommGroupScheme.hom (CommGroupScheme.kernelι P.quotientMap) ≫ CommGroupScheme.hom i)
    infer_instance
  -- The pairing and the rank of the rational Tate module.
  have hu₁ : IsUnit ((ℓ : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)) := by
    simpa using hu 1
  have hζ : ∀ m : ℕ, ∃ ζ : L, IsPrimitiveRoot ζ (ℓ ^ m) := by
    intro m
    have hm : IsUnit ((ℓ ^ m : ℕ) : W) := by simpa using hℓ.pow m
    obtain ⟨ζ, hζ⟩ := Langlands.CommutativeAlgebra.StrictlyHenselianKummerUnits.exists_isPrimitiveRoot
      hm (pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero)
    exact ⟨algebraMap W L ζ, hζ.map_of_injective (IsFractionRing.injective W L)⟩
  obtain ⟨β, hβ, hβinv⟩ := hPair L A ℓ hζ Ω s hu
  obtain ⟨-, hVfin, hVrank⟩ := Tate.PrimeAdic.geometricPrimeAdicRank _ A d hA ℓ hu₁ Ω s
  have : FiniteDimensional ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) := hVfin
  obtain ⟨e⟩ := hFix W L A N ℓ hℓ Ω s hu J i hi
  exact echelonTwo_of_finrank
    (⇑(Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
      torsionFiniteEtale A ℓ hu)) β hβ hβinv d P.torusRank hVrank
    (by rw [e.finrank_eq]; exact hJrank)
    (hTor W L A N ℓ hℓ P.torusRank t ht Ω s hu) g h

end Langlands.AbelianScheme
