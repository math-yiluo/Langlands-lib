import Langlands.GroupScheme.Absolute.AutomorphismStableBorelStatement
import Langlands.GroupScheme.Absolute.AutomorphismStableBorelConstruction
import Langlands.GroupScheme.Absolute.AveragedCocharacterWeights
import Langlands.GroupScheme.Absolute.TwistedConjugationDensity
import Langlands.GroupScheme.Absolute.BorelConjugacyProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy

/-! # Every automorphism of a connected linear algebraic group fixes a Borel subgroup -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- **An automorphism fixes a Borel subgroup** (Steinberg, *Endomorphisms of linear algebraic
groups*, Theorem 7.2, for automorphisms). -/
theorem automorphismStableBorel : AutomorphismStableBorelStatement.{u} := by
  intro K _ _ H _ _ _ α
  obtain ⟨T, B, iB, t, ν, hT, ht, hiB, hBaff, hν⟩ :=
    AutomorphismStableBorel.exists_isBorelSubgroup_weightSpace_nonneg_le H
  have : Smooth B.X.hom := hiB.smooth
  have : ConnectedSpace B.X.left := hiB.connectedSpace
  -- Borel conjugacy moves `α(B)` back onto `B`.
  obtain ⟨g, φ, hφ⟩ :=
    (borelConjugacy K H).2 B B (iB ≫ α.asIso.hom) iB (hiB.comp_iso α.asIso) hiB
  -- Conjugacy of maximal tori in `B` moves `φ(T)` back onto `T`.
  have htB : IsMaximalTorus t := IsMaximalTorus.of_comp hiB.isClosedSubgroup ht
  obtain ⟨b₁, ψ, hψ⟩ :=
    maximalTorusConjugacy K B T T (t ≫ φ.hom) t (htB.comp_iso φ) htB
  -- The modified automorphism `σ = int(c) ∘ α` stabilizes both `B` and `T`.
  obtain ⟨c, hc⟩ : ∃ c, c = (b₁ ≫ iB.hom.hom) * g := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : H ⟶ H, σ = α.asIso.hom ≫ (H.innerIso c).hom := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂def⟩ : ∃ f₂ : B ⟶ B, f₂ = φ.hom ≫ (B.innerIso b₁).hom := ⟨_, rfl⟩
  have : IsIso σ := by
    rw [hσ]
    infer_instance
  have hf₂ : f₂ ≫ iB = iB ≫ σ := by
    rw [hf₂def, hσ, hc, innerIso_mul_hom, Category.assoc φ.hom, ← comp_innerIso_hom_comp,
      ← Category.assoc φ.hom, ← hφ]
    simp only [Category.assoc]
  have hβ : CommGroupScheme.groupHom ψ.hom ≫ (t ≫ iB) = (t ≫ iB) ≫ σ := by
    rw [← Category.assoc, ← hψ]
    simp only [Category.assoc]
    rw [← hf₂, hf₂def, Category.assoc]
  -- An averaged cocharacter whose weight spaces are `dσ`-stable.
  obtain ⟨κ, hκσ, hκ⟩ := exists_cocharacter_weightSpace_stable hT (t ≫ iB) σ ψ.hom hβ ν
  have hstab : ∀ X ∈ LinearMap.range (Lie.targetMapLinear iB K),
      Lie.targetMapLinear σ K X ∈ LinearMap.range (Lie.targetMapLinear iB K) := by
    rintro X ⟨Y, rfl⟩
    refine ⟨Lie.targetMapLinear f₂ K Y, ?_⟩
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← LinearMap.comp_apply,
      ← Lie.targetMapLinear_comp, hf₂]
  have h0 := hκ _ hstab hν
  -- Twisted conjugation by `σ` has dense, hence full, image.
  have hdense := TwistedConjugation.denseRange_twistedConjugation iB σ
    (CommGroupScheme.groupHom κ ≫ t) (by simpa only [Category.assoc] using hκσ)
    (by simpa only [Category.assoc] using h0)
  obtain ⟨x, b, hxb⟩ := TwistedConjugation.exists_eq_of_denseRange hiB σ f₂ hf₂ hdense c⁻¹
  have hσx : x ≫ σ.hom.hom = c * (x ≫ α.asIso.hom.hom.hom) * c⁻¹ := by
    rw [hσ, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  rw [hσx] at hxb
  have hpt : x * (b ≫ iB.hom.hom) * c = x ≫ α.asIso.hom.hom.hom := by
    calc x * (b ≫ iB.hom.hom) * c
        = x * (b ≫ iB.hom.hom) * (c * (x ≫ α.asIso.hom.hom.hom) * c⁻¹)⁻¹ * c *
            (x ≫ α.asIso.hom.hom.hom) := by group
      _ = x ≫ α.asIso.hom.hom.hom := by rw [hxb]; group
  -- The conjugate `x B x⁻¹` is the required `α`-stable Borel subgroup.
  refine ⟨B, iB ≫ (H.innerIso x).hom, f₂ ≫ (B.innerIso b).hom,
    hiB.comp_iso (H.innerIso x), ?_⟩
  have e1 : (B.innerIso b).hom ≫ iB = iB ≫ (H.innerIso (b ≫ iB.hom.hom)).hom :=
    (comp_innerIso_hom_comp iB b).symm
  calc (f₂ ≫ (B.innerIso b).hom) ≫ iB ≫ (H.innerIso x).hom
      = (f₂ ≫ iB) ≫ (H.innerIso (b ≫ iB.hom.hom)).hom ≫ (H.innerIso x).hom := by
        rw [Category.assoc f₂ (B.innerIso b).hom, ← Category.assoc _ iB, e1]
        simp only [Category.assoc]
    _ = iB ≫ α.asIso.hom ≫ (H.innerIso (x * (b ≫ iB.hom.hom) * c)).hom := by
        rw [hf₂, hσ]
        simp only [Category.assoc, innerIso_mul_hom]
    _ = (iB ≫ (H.innerIso x).hom) ≫ α.asIso.hom := by
        rw [hpt, comp_innerIso_hom_comp]
        simp only [Category.assoc]

end Langlands.GroupScheme
