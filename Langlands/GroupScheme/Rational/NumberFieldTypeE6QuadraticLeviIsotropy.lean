import Langlands.GroupScheme.Rational.AnisotropicQuadraticLeviDescent
import Langlands.GroupScheme.Rational.AnisotropicQuadraticTypeAScalarPresentation
import Langlands.GroupScheme.Rational.NumberFieldHermitianMatrixIsotropy
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.TypeE6ComplementaryLeviSubgroup
import Langlands.GroupScheme.Rational.TypeE6ShortArmCenterLeviDimension

/-! # Isotropy from the two-chain E₆ Levi over a quadratic extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.CartanE6Root

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

open scoped Classical in
private theorem TitsIndexData.exists_cocharacter_of_marked_vertex
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)
    (a : d.Vertex) (ha : a ∈ d.distinguishedVertices)
    (hfix : ∀ σ : SeparableClosure k ≃ₐ[k] SeparableClosure k, d.star σ a = a) :
    ∃ (m : ℤ) (ν : cocharacterLattice d.splitTorus), 0 < m ∧
      ∀ c : d.Vertex, d.pinning.rootDatum.root' c.val (d.absoluteCocharacter ν) =
        if c = a then m else 0 := by
  classical
  have hstar (σ : SeparableClosure k ≃ₐ[k] SeparableClosure k) (c : d.Vertex) :
      d.star σ c ∈ ({a} : Set d.Vertex) ↔ c ∈ ({a} : Set d.Vertex) := by
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hc
      have h := congrArg (d.star σ⁻¹) (hc.trans (hfix σ).symm)
      simpa only [← d.star_mul, inv_mul_cancel, d.star_one] using h
    · rintro rfl
      exact hfix σ
  obtain ⟨m, ν, hm, hν⟩ := d.exists_scaled_cocharacter_of_marked_face {a}
    (Set.singleton_subset_iff.mpr ha) hstar
  exact ⟨m, ν, hm, fun c => by simpa only [d.root'_absoluteCocharacter, Set.mem_singleton_iff] using hν c⟩

/-- Marked short-arm and central vertices of an inner E₆ index over a quadratic extension
force isotropy over the totally complex ground field. -/
def NumberFieldTotallyComplexTypeE6QuadraticLeviIsotropyStatement : Prop :=
  ∀ (F K : Type u) [Field F] [NumberField F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K], IsTotallyComplex F → Module.finrank F K = 2 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsSimplyConnected G →
      let GK := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
      ∀ (d : TitsIndexData GK) (e : d.Vertex ≃ Fin 6),
        (∀ a b, d.cartan a b = CartanMatrix.E 6 (e a) (e b)) →
        (∀ (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) (a : d.Vertex), d.star σ a = a) →
        e.symm 1 ∈ d.distinguishedVertices → e.symm 3 ∈ d.distinguishedVertices →
        ¬ IsAnisotropic G

theorem numberFieldTotallyComplexTypeE6QuadraticLeviIsotropy :
    NumberFieldTotallyComplexTypeE6QuadraticLeviIsotropyStatement.{u} := by
  intro F K _ _ _ _ _ _ hF hK G _ _ hsc GK d e hE hstar h₁ h₃ hAni
  have hscK : IsSimplyConnected GK := isSimplyConnectedFieldExtension F K G hsc
  have hmark (a : d.Vertex) (ha : e a ∈ shortArmAndCenter) : a ∈ d.distinguishedVertices := by
    simp only [shortArmAndCenter, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h
    · exact (e.injective ((e.apply_symm_apply 1).trans h.symm)) ▸ h₁
    · exact (e.injective ((e.apply_symm_apply 3).trans h.symm)) ▸ h₃
  have hstable (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) (a : d.Vertex) :
      e (d.star σ a) ∈ shortArmAndCenter ↔ e a ∈ shortArmAndCenter := by rw [hstar σ a]
  obtain ⟨hDimG, m, ν, hm, hν, hpar, hDimP, hDimM⟩ :=
    typeE6ShortArmCenterLeviDimension K GK d e hscK hE hmark hstable
  obtain ⟨m₁, ν₁, hm₁, hν₁⟩ := d.exists_cocharacter_of_marked_vertex (e.symm 1) h₁
    (fun σ => hstar σ _)
  obtain ⟨m₃, ν₃, hm₃, hν₃⟩ := d.exists_cocharacter_of_marked_vertex (e.symm 3) h₃
    (fun σ => hstar σ _)
  let : IsAffine GK.X.left := isAffine_of_isAffineHom GK.X.hom
  let χ := CommGroupScheme.groupHom ν ≫ d.splitInclusion
  obtain ⟨H, i, hi, hH, g, hg⟩ := hAni.exists_conjugateDynamicLevi_over_quadratic F K G
    hsc.isSemisimple hK χ hpar 30 (by rw [hDimG, hDimP]) (by rw [hDimM, hDimG])
  obtain ⟨A, j, hj, hscA, q, f, hA⟩ := d.exists_complementaryTypeA2_of_conjugateLevi
    e hsc hE i hi hH ν ν₁ ν₃ m m₁ m₃ hm hm₁ hm₃ hν
    (fun a => by simpa only [Equiv.eq_symm_apply] using hν₁ a)
    (fun a => by simpa only [Equiv.eq_symm_apply] using hν₃ a) g hg
  let : Algebra.IsQuadraticExtension F K := ⟨hK⟩
  let : IsAffineHom A.X.hom := hj.isAffineHom
  let : LocallyOfFiniteType A.X.hom := hj.locallyOfFiniteType
  have hAniA : IsAnisotropic A := by
    change splitRank A = 0
    exact nonpos_iff_eq_zero.mp ((splitRank_le_of_isClosedSubgroup j hj).trans hAni.le)
  obtain ⟨_, ⟨p⟩⟩ := hAniA.exists_quadratic_typeA_hermitian_presentation hscA q (by decide) f hA
  exact (p.not_isAnisotropic_of_totallyComplex hF (by decide)) hAniA

end Langlands.GroupScheme
