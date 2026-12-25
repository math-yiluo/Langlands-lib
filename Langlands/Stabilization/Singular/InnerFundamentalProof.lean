import Langlands.Stabilization.Singular.InnerFundamental
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapCoroots

/-! # Inner twisting on the algebraic fundamental group: the proof -/

noncomputable section

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]
  {J G : GroupScheme (Spec (CommRingCat.of k))}

/-- Over a separable closure, the chosen geometric tori are matched through every
isomorphism of the geometric groups. -/
theorem exists_matchesTori [IsSepClosure k E] (a : Choice k J) (b : Choice k G)
    (φ : (GroupScheme.baseChange (algebraBaseMap k E)).obj J ≅
      (GroupScheme.baseChange (algebraBaseMap k E)).obj G) :
    ∃ t, MatchesTori E a b φ t := by
  have hJ := a.isCover.isConnectedReductive
  have hG := b.isCover.isConnectedReductive
  have hGE := connectedReductiveFieldExtensionStatement k E G hG
  have := hGE.smooth
  have := hGE.isAffineHom
  have := hGE.connectedSpace
  obtain ⟨g, e, he⟩ := smoothMaximalSplitTorusConjugacy E _ _ _ _ _
    ((Choice.isMaximalSplitTorus_baseChange (E := E) hJ a).comp_iso φ)
    (Choice.isMaximalSplitTorus_baseChange (E := E) hG b)
  exact ⟨CommGroupScheme.isoOfGroupIso e, g, he⟩

namespace MatchesTori

variable {a : Choice k J} {b : Choice k G}
  {φ : (GroupScheme.baseChange (algebraBaseMap k E)).obj J ≅
    (GroupScheme.baseChange (algebraBaseMap k E)).obj G}
  {t t' : (CommGroupScheme.baseChange (algebraBaseMap k E)).obj a.torus ≅
    (CommGroupScheme.baseChange (algebraBaseMap k E)).obj b.torus}

/-- A matching through `φ` gives a matching through `φ⁻¹` in the opposite direction. -/
theorem symm (h : MatchesTori E a b φ t) : MatchesTori E b a φ.symm t.symm := by
  unfold MatchesTori at *
  have key : CommGroupScheme.groupHom t.inv ≫ CommGroupScheme.groupHom t.hom = 𝟙 _ := by
    change CommGroupScheme.groupHom (t.inv ≫ t.hom) = _
    rw [Iso.inv_hom_id]
    rfl
  have h1 := (h.symm.precomp (CommGroupScheme.groupHom t.inv)).postcomp φ.inv
  simp only [Category.assoc] at h1
  rw [reassoc_of% key, Iso.hom_inv_id, Category.comp_id] at h1
  exact h1

/-- A matching carries the coroot image of `a` into the coroot image of `b`: the
isomorphism followed by the conjugation lifts to the simply connected covers. -/
theorem mem_corootImage (h : MatchesTori E a b φ t) {ν : a.lattice E}
    (hν : ν ∈ a.corootImage E) : ν ≫ t.hom ∈ b.corootImage E := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨ψ, hψ⟩ := (a.isCover.fieldBaseChange E).exists_comp_eq_comp_iso
    (b.isCover.fieldBaseChange E)
    (φ ≪≫ ((GroupScheme.baseChange (algebraBaseMap k E)).obj G).innerIso g)
  obtain ⟨m, rfl⟩ := hν
  refine b.mem_corootImage_of_lift (CommGroupScheme.groupHom m ≫
    (GroupScheme.baseChange (algebraBaseMap k E)).map a.scInclusion ≫ ψ) _ ?_
  have hsq := congrArg (GroupScheme.baseChange (algebraBaseMap k E)).map
    (subgroupIntersection_condition (a.covering ≫ a.derivedInclusion) a.inclusion)
  simp only [Functor.map_comp, Iso.trans_hom] at hsq hψ ⊢
  change _ = CommGroupScheme.groupHom m ≫
    (GroupScheme.baseChange (algebraBaseMap k E)).map
      (subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion) ≫
    CommGroupScheme.groupHom t.hom ≫ (GroupScheme.baseChange (algebraBaseMap k E)).map b.inclusion
  rw [← hg]
  simp only [Category.assoc, hψ]
  rw [reassoc_of% hsq]

/-- Two matchings differ by a geometric conjugation of the chosen torus of `b` into itself. -/
theorem exists_isConjugationComparison (h : MatchesTori E a b φ t)
    (h' : MatchesTori E a b φ t') :
    ∃ n, b.IsConjugationComparison E b n (t.symm ≪≫ t') := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨g' * g⁻¹, ?_⟩
  unfold Choice.IsConjugationComparison
  have key : CommGroupScheme.groupHom t.inv ≫ CommGroupScheme.groupHom t.hom = 𝟙 _ := by
    change CommGroupScheme.groupHom (t.inv ≫ t.hom) = _
    rw [Iso.inv_hom_id]
    rfl
  have hb : (GroupScheme.baseChange (algebraBaseMap k E)).map b.inclusion =
      CommGroupScheme.groupHom t.inv ≫
        ((GroupScheme.baseChange (algebraBaseMap k E)).map a.inclusion ≫ φ.hom) ≫
          (((GroupScheme.baseChange (algebraBaseMap k E)).obj G).innerIso g).hom := by
    rw [hg, ← Category.assoc, key, Category.id_comp]
  change _ = CommGroupScheme.groupHom t.inv ≫ CommGroupScheme.groupHom t'.hom ≫
    (GroupScheme.baseChange (algebraBaseMap k E)).map b.inclusion
  rw [← hg', innerIso_mul_hom, innerIso_inv_hom, hb]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Two matchings induce the same class of every cocharacter modulo the coroot image. -/
theorem projection_eq [IsSepClosure k E] (h : MatchesTori E a b φ t)
    (h' : MatchesTori E a b φ t') (ν : a.lattice E) :
    b.projection E (ν ≫ t'.hom) = b.projection E (ν ≫ t.hom) := by
  obtain ⟨n, hn⟩ := h.exists_isConjugationComparison h'
  have hmem := Choice.IsConjugationComparison.sub_mem_corootImage
    b.isCover.isConnectedReductive hn (ν ≫ t.hom)
  have hcomp : (ν ≫ t.hom) ≫ (t.symm ≪≫ t').hom = ν ≫ t'.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hcomp] at hmem
  exact (Submodule.Quotient.eq _).mpr hmem

/-- The Galois descent transport of a matching is again a matching, because the Galois
conjugate of `φ` is conjugate to `φ`; the transported torus isomorphism intertwines the
Galois actions on cocharacters. -/
theorem exists_galois (hφ : IsInnerGeometric E φ) (h : MatchesTori E a b φ t)
    (σ : E ≃ₐ[k] E) :
    ∃ t' : (CommGroupScheme.baseChange (algebraBaseMap k E)).obj a.torus ≅
        (CommGroupScheme.baseChange (algebraBaseMap k E)).obj b.torus,
      MatchesTori E a b φ t' ∧
        ∀ ν : a.lattice E,
          cocharacterLattice.galoisRepresentation k E b.torus σ (ν ≫ t.hom) =
            cocharacterLattice.galoisRepresentation k E a.torus σ ν ≫ t'.hom := by
  have hα := galoisBaseMap_over k E σ
  let t' := (CommGroupScheme.descentBaseChangeIso _ _ hα a.torus).symm ≪≫
    (CommGroupScheme.baseChange (galoisBaseMap k E σ)).mapIso t ≪≫
      CommGroupScheme.descentBaseChangeIso _ _ hα b.torus
  have ht' : CommGroupScheme.groupHom t'.hom =
      (descentBaseChangeIso _ _ hα a.torus.toGrp).inv ≫
        (GroupScheme.baseChange (galoisBaseMap k E σ)).map (CommGroupScheme.groupHom t.hom) ≫
          (descentBaseChangeIso _ _ hα b.torus.toGrp).hom := rfl
  have hc : HomConjugate ((GroupScheme.baseChange (algebraBaseMap k E)).map a.inclusion ≫
      (descentBaseChangeIso _ _ hα J).inv ≫
        (GroupScheme.baseChange (galoisBaseMap k E σ)).map φ.hom ≫
          (descentBaseChangeIso _ _ hα G).hom)
      (CommGroupScheme.groupHom t'.hom ≫
        (GroupScheme.baseChange (algebraBaseMap k E)).map b.inclusion) := by
    obtain ⟨g', hg'⟩ := ((h.baseChange (galoisBaseMap k E σ)).postcomp
      (descentBaseChangeIso _ _ hα G).hom).precomp
        (descentBaseChangeIso _ _ hα a.torus.toGrp).inv
    refine ⟨g', ?_⟩
    simp only [Category.assoc, Functor.map_comp] at hg'
    rw [descentBaseChangeIso_naturality _ _ hα b.inclusion] at hg'
    have hna : (GroupScheme.baseChange (algebraBaseMap k E)).map a.inclusion =
        (descentBaseChangeIso _ _ hα a.torus.toGrp).inv ≫
          (GroupScheme.baseChange (galoisBaseMap k E σ)).map
            ((GroupScheme.baseChange (algebraBaseMap k E)).map a.inclusion) ≫
            (descentBaseChangeIso _ _ hα J).hom := by
      rw [descentBaseChangeIso_naturality _ _ hα a.inclusion, Iso.inv_hom_id_assoc]
    rw [hna, ht']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact hg'
  refine ⟨t', ((hφ σ).precomp _).trans hc, fun ν => ?_⟩
  apply Additive.toMul.injective
  change transportCocharacter _ _ hα b.torus.toGrp
      (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom t.hom) =
    transportCocharacter _ _ hα a.torus.toGrp (CommGroupScheme.groupHom ν) ≫
      CommGroupScheme.groupHom t'.hom
  rw [ht']
  simp only [transportCocharacter, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

end MatchesTori

/-- **Inner twisting on the algebraic fundamental group.** For an inner twisting
`φ : J_E ≅ G_E` over a separable closure, the chosen geometric tori are matched through `φ`,
and there is a unique integral linear equivalence of the presentations of the algebraic
fundamental groups computed by every matching; it commutes with the Galois actions. -/
theorem innerFundamental : InnerFundamentalStatement.{u} := by
  intro k E _ _ _ _ J G a b φ hφ
  obtain ⟨t₀, h₀⟩ := exists_matchesTori a b φ
  have h₀' := h₀.symm
  let F : a.atChoice E →ₗ[ℤ] b.atChoice E :=
    (a.corootImage E).mapQ (b.corootImage E) (a.torusLatticeMap b E t₀.hom)
      (fun _ hν => h₀.mem_corootImage hν)
  let B : b.atChoice E →ₗ[ℤ] a.atChoice E :=
    (b.corootImage E).mapQ (a.corootImage E) (b.torusLatticeMap a E t₀.symm.hom)
      (fun _ hν => h₀'.mem_corootImage hν)
  have hF : ∀ ν : a.lattice E, F (a.projection E ν) = b.projection E (ν ≫ t₀.hom) :=
    fun _ => rfl
  have hB : ∀ ν : b.lattice E, B (b.projection E ν) = a.projection E (ν ≫ t₀.symm.hom) :=
    fun _ => rfl
  let e : a.atChoice E ≃ₗ[ℤ] b.atChoice E := LinearEquiv.ofLinearMap F B
    (Submodule.linearMap_qext _ (LinearMap.ext fun ν => by
      change F (B (b.projection E ν)) = b.projection E ν
      rw [hB, hF, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]))
    (Submodule.linearMap_qext _ (LinearMap.ext fun ν => by
      change B (F (a.projection E ν)) = a.projection E ν
      rw [hF, hB, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  have he : ∀ t, MatchesTori E a b φ t → ∀ ν : a.lattice E,
      e (a.projection E ν) = b.projection E (ν ≫ t.hom) := fun t ht ν =>
    (hF ν).trans (h₀.projection_eq ht ν).symm
  refine ⟨⟨t₀, h₀⟩, e, ⟨he, fun σ x => ?_⟩, fun e' he' => ?_⟩
  · obtain ⟨ν, rfl⟩ := (a.corootImage E).mkQ_surjective x
    obtain ⟨t', ht', hgal⟩ := h₀.exists_galois hφ σ
    change e (a.galoisRepresentation E σ (a.projection E ν)) =
      b.galoisRepresentation E σ (e (a.projection E ν))
    rw [Choice.galoisRepresentation_projection, he t' ht', he t₀ h₀,
      Choice.galoisRepresentation_projection, hgal]
  · refine LinearEquiv.ext fun x => ?_
    obtain ⟨ν, rfl⟩ := (a.corootImage E).mkQ_surjective x
    change e' (a.projection E ν) = e (a.projection E ν)
    rw [he'.1 t₀ h₀ ν, he t₀ h₀ ν]

end Langlands.Stabilization.Singular
