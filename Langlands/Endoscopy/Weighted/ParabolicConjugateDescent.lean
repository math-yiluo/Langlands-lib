import Langlands.Endoscopy.Weighted.AssociatedCocharacterData
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.OptimalDescent
import Langlands.GroupScheme.Rational.BorelCocharacterConjugacy
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy
import Langlands.GroupScheme.Rational.RootSubgroupGaloisTransport
import Langlands.Geometry.Building.TwistedFixedTranslationLattice
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.Rational.RelativeRoots

/-!
# Rational descent of a parabolic conjugate of a cocharacter

Let `k` be a field with separable closure `L`, `ι : H ⟶ G` a homomorphism of groups over `k` with
`H` connected reductive, and `φ` a cocharacter of `G_L` whose Galois transports are conjugates of
`φ` by rational points of `P(φ)`. This file proves that if some cocharacter of `H_L` maps to a
`P(φ)(L)`-conjugate of `φ`, then some cocharacter of `H` defined over `k` does.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

attribute [local instance] baseChange_isAffineHom

section Torus

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

set_option backward.isDefEq.respectTransparency false in
/-- Two cocharacters of a torus mapping to `G` that are conjugate by a rational point of the
dynamic parabolic of the second are equal. -/
theorem groupHom_comp_eq_of_innerIso_comp_eq_of_mem_parabolic [IsSeparated G.X.hom]
    (i : T.toGrp ⟶ G) (ν₁ ν₂ : cocharacterLattice T) (g : GroupScheme.rationalPoints G)
    (hg : g ∈ (Dynamic.parabolic (CommGroupScheme.groupHom ν₂ ≫ i)).rationalPoints)
    (h : (CommGroupScheme.groupHom ν₁ ≫ i) ≫ (G.innerIso g).hom =
      CommGroupScheme.groupHom ν₂ ≫ i) :
    CommGroupScheme.groupHom ν₁ ≫ i = CommGroupScheme.groupHom ν₂ ≫ i := by
  let χ := CommGroupScheme.groupHom ν₂ ≫ i
  apply hom_ext_points
  intro V t
  let x := t ≫ (CommGroupScheme.groupHom ν₁ ≫ i).hom.hom
  let y := t ≫ χ.hom.hom
  let a : V ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk V.hom
  have hx : x ∈ (Dynamic.centralizer χ).carrier V := by
    apply range_le_centralizer_groupHom_comp i ν₂ V
    exact SubgroupFunctor.mem_range.mpr ⟨t ≫ (CommGroupScheme.groupHom ν₁).hom.hom,
      by simp only [x, Grp.comp_hom_hom, Category.assoc]⟩
  have hy : y ∈ (Dynamic.centralizer χ).carrier V := by
    apply range_le_centralizer_groupHom_comp i ν₂ V
    exact SubgroupFunctor.mem_range.mpr ⟨t ≫ (CommGroupScheme.groupHom ν₂).hom.hom,
      by simp only [y, χ, Grp.comp_hom_hom, Category.assoc]⟩
  let q : (Dynamic.parabolic χ).carrier V :=
    ⟨a ≫ g, (Dynamic.parabolic χ).comp_mem a hg⟩
  let intoP := Subgroup.inclusion (Dynamic.centralizer_le_parabolic χ V)
  have hc : q * intoP ⟨x, hx⟩ * q⁻¹ = intoP ⟨y, hy⟩ := by
    apply Subtype.ext
    change (a ≫ g) * x * (a ≫ g)⁻¹ = y
    rw [comp_eq_constantPoint a g]
    have ht := congrArg (fun f => t ≫ f.hom.hom) h
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom] at ht
    exact ht
  let π := Dynamic.limitHom χ V
  have hxy : π q * (⟨x, hx⟩ : (Dynamic.centralizer χ).carrier V) * (π q)⁻¹ = ⟨y, hy⟩ := by
    have hp := congrArg π hc
    simpa only [π, intoP, map_mul, map_inv, Dynamic.limitHom_inclusion] using hp
  have hcomm := (mem_torusCentralizer χ).mp
    (by rw [torusCentralizer_gm_eq_dynamicCentralizer]; exact (π q).2) V (𝟙 V) t
  rw [Category.id_comp] at hcomm
  change Commute (π q : V ⟶ G.X) y at hcomm
  have hxy' := congrArg Subtype.val hxy
  change (π q : V ⟶ G.X) * x * (π q : V ⟶ G.X)⁻¹ = y at hxy'
  change x = y
  calc
    x = (π q : V ⟶ G.X)⁻¹ * y * (π q : V ⟶ G.X) := by rw [← hxy']; group
    _ = y := by
      rw [hcomm.inv_left.eq]
      group

end Torus

section Parabolic

variable {S : Scheme.{u}} {G : GroupScheme S}

/-- If `g ∈ P(φ)` and `x ∈ P(Int(g) ∘ φ)`, then `x g ∈ P(φ)`. -/
theorem mul_mem_parabolic_of_mem_parabolic_comp_innerIso (φ : (Gm S).toGrp ⟶ G)
    {g x : Over.mk (𝟙 S) ⟶ G.X} (hg : g ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 S)))
    (hx : x ∈ (Dynamic.parabolic (φ ≫ (G.innerIso g).hom)).carrier (Over.mk (𝟙 S))) :
    x * g ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 S)) := by
  have h1 : g⁻¹ * x * g ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 S)) := by
    rw [Dynamic.mem_parabolic_conj φ g, constantPoint_self,
      show g * (g⁻¹ * x * g) * g⁻¹ = x by group]
    exact hx
  rw [show x * g = g * (g⁻¹ * x * g) by group]
  exact Subgroup.mul_mem _ hg h1

end Parabolic

section Descent

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

/-- The cocharacters of `H_L` whose image in `G_L` is the conjugate of `φ` by a rational point of
`P(φ)`. -/
def parabolicConjugateFamily (incl : H ⟶ G)
    (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G) :
    Set ((Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H) :=
  {ψ | ∃ g ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of L)))),
    ψ ≫ (GroupScheme.baseChange (algebraBaseMap k L)).map incl =
      φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso g).hom}

/-- The family `parabolicConjugateFamily incl φ` is stable under conjugation by the rational points
of the dynamic parabolic of each of its members. -/
theorem parabolicConjugateFamily_stable (incl : H ⟶ G)
    (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    {ψ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H}
    (hψ : ψ ∈ parabolicConjugateFamily incl φ)
    {p : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap k L)).obj H).X}
    (hp : p ∈ (Dynamic.parabolic ψ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of L))))) :
    ψ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj H).innerIso p).hom ∈
      parabolicConjugateFamily incl φ := by
  obtain ⟨g, hg, hψg⟩ := hψ
  let incL := (GroupScheme.baseChange (algebraBaseMap k L)).map incl
  have hx : p ≫ incL.hom.hom ∈ (Dynamic.parabolic (φ ≫
      (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso g).hom)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of L)))) := by
    rw [← hψg]
    exact Dynamic.parabolic_le_comap ψ incL _ hp
  refine ⟨p ≫ incL.hom.hom * g, mul_mem_parabolic_of_mem_parabolic_comp_innerIso φ hg hx, ?_⟩
  rw [Category.assoc, ← comp_innerIso_hom_comp, ← Category.assoc, hψg, innerIso_mul_hom,
    Category.assoc]

/-- If every Galois transport of `φ` is a conjugate of `φ` by a rational point of `P(φ)`, then the
family `parabolicConjugateFamily incl φ` is stable under Galois transport. -/
theorem parabolicConjugateFamily_galois (incl : H ⟶ G)
    (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    (hφgal : ∀ σ : L ≃ₐ[k] L,
      ∃ g ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of L)))),
        transportCocharacter (algebraBaseMap k L) (galoisBaseMap k L σ)
            (galoisBaseMap_over k L σ) G φ =
          φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso g).hom)
    {ψ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H}
    (hψ : ψ ∈ parabolicConjugateFamily incl φ) (σ : L ≃ₐ[k] L) :
    transportCocharacter (algebraBaseMap k L) (galoisBaseMap k L σ)
        (galoisBaseMap_over k L σ) H ψ ∈ parabolicConjugateFamily incl φ := by
  obtain ⟨g, hg, hψg⟩ := hψ
  obtain ⟨gσ, hgσ, hφσ⟩ := hφgal σ
  refine ⟨GaloisPointComparison.rationalConjugate k L G σ g * gσ, ?_, ?_⟩
  · apply mul_mem_parabolic_of_mem_parabolic_comp_innerIso φ hgσ
    rw [← hφσ, Dynamic.parabolic_transportCocharacter_eq_descentTransport]
    exact (GaloisPointComparison.rationalConjugate_mem_galoisTransport_iff k L G σ _ g).mpr hg
  · rw [← transportCocharacter_naturality, hψg,
      Langlands.Geometry.Building.TwistedFixedTranslation.transportCocharacter_comp_innerIso,
      hφσ, Category.assoc, ← innerIso_mul_hom]

/-- Two cocharacters of a maximal torus of `H_L` whose images lie in
`parabolicConjugateFamily incl φ` are equal, when `incl` stays a monomorphism after base change. -/
theorem parabolicConjugateFamily_uniq [IsAffineHom G.X.hom] (incl : H ⟶ G)
    (hmono : Mono ((GroupScheme.baseChange (algebraBaseMap k L)).map incl).hom.hom.left)
    (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    {T : CommGroupScheme (Spec (CommRingCat.of L))}
    (i : T.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap k L)).obj H) (hi : IsMaximalTorus i)
    (ν₁ ν₂ : cocharacterLattice T)
    (hν₁ : CommGroupScheme.groupHom ν₁ ≫ i ∈ parabolicConjugateFamily incl φ)
    (hν₂ : CommGroupScheme.groupHom ν₂ ≫ i ∈ parabolicConjugateFamily incl φ) : ν₁ = ν₂ := by
  obtain ⟨g₁, hg₁, h₁⟩ := hν₁
  obtain ⟨g₂, hg₂, h₂⟩ := hν₂
  let incL := (GroupScheme.baseChange (algebraBaseMap k L)).map incl
  have h₁' : CommGroupScheme.groupHom ν₁ ≫ i ≫ incL =
      φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso g₁).hom := by
    rw [← Category.assoc]; exact h₁
  have h₂' : CommGroupScheme.groupHom ν₂ ≫ i ≫ incL =
      φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso g₂).hom := by
    rw [← Category.assoc]; exact h₂
  have hmem : g₂ * g₁⁻¹ ∈ (Dynamic.parabolic (CommGroupScheme.groupHom ν₂ ≫ i ≫ incL)).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of L)))) := by
    have hx : g₁⁻¹ * g₂ ∈ (Dynamic.parabolic φ).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of L)))) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hg₁) hg₂
    rw [Dynamic.mem_parabolic_conj φ g₂, constantPoint_self,
      show g₂ * (g₁⁻¹ * g₂) * g₂⁻¹ = g₂ * g₁⁻¹ by group] at hx
    rw [h₂']
    exact hx
  have hconj : (CommGroupScheme.groupHom ν₁ ≫ i ≫ incL) ≫
      (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso (g₂ * g₁⁻¹)).hom =
        CommGroupScheme.groupHom ν₂ ≫ i ≫ incL := by
    rw [h₁', h₂', Category.assoc, ← innerIso_mul_hom, inv_mul_cancel_right]
  have heq := groupHom_comp_eq_of_innerIso_comp_eq_of_mem_parabolic (i ≫ incL) ν₁ ν₂
    (g₂ * g₁⁻¹) hmem hconj
  have hi' : Mono i.hom.hom.left := IsClosedSubgroup.mono hi.2.1
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  have h3 : ((CommGroupScheme.groupHom ν₁).hom.hom.left ≫ i.hom.hom.left) ≫ incL.hom.hom.left =
      ((CommGroupScheme.groupHom ν₂).hom.hom.left ≫ i.hom.hom.left) ≫ incL.hom.hom.left := by
    simpa only [Grp.comp_hom_hom, Over.comp_left, Category.assoc] using
      congrArg (fun f => f.hom.hom.left) heq
  exact (cancel_mono i.hom.hom.left).mp ((cancel_mono incL.hom.hom.left).mp h3)

/-- **Rational descent of a parabolic conjugate.** Let `H` be connected reductive over `k`, with
separable closure `L`, and let `incl : H ⟶ G` stay a monomorphism after base change to `L`. Let `φ`
be a cocharacter of `G_L` each of whose Galois transports is a conjugate of `φ` by a rational point
of `P(φ)`. If some cocharacter of `H_L` maps to a `P(φ)(L)`-conjugate of `φ`, then so does the base
change of some cocharacter of `H` defined over `k`. -/
theorem exists_cocharacter_baseChange_mem_parabolicConjugateFamily [IsGalois k L] [IsSepClosed L]
    [IsAffineHom G.X.hom] (hH : IsConnectedReductive H) (incl : H ⟶ G)
    (hmono : Mono ((GroupScheme.baseChange (algebraBaseMap k L)).map incl).hom.hom.left)
    (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    (hφgal : ∀ σ : L ≃ₐ[k] L,
      ∃ g ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of L)))),
        transportCocharacter (algebraBaseMap k L) (galoisBaseMap k L σ)
            (galoisBaseMap_over k L σ) G φ =
          φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso g).hom)
    (hne : (parabolicConjugateFamily incl φ).Nonempty) :
    ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H,
      Dynamic.baseChangeCocharacter (algebraBaseMap k L) χ ∈ parabolicConjugateFamily incl φ :=
  exists_cocharacter_baseChange_mem_of_optimal_properties hH _ hne
    (fun _ hψ _ hp => parabolicConjugateFamily_stable incl φ hψ hp)
    (fun _ hψ σ => parabolicConjugateFamily_galois incl φ hφgal hψ σ)
    (fun i hi ν₁ ν₂ hν₁ hν₂ => parabolicConjugateFamily_uniq incl hmono φ i hi ν₁ ν₂ hν₁ hν₂)

end Descent

end Langlands.Endoscopy.Weighted.GradedNilpotent
