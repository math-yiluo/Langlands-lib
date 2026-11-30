import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierTypesExceptional
import Langlands.Correspondence.Laumon.FourierTypes.ClosedPoint
import WeilConjectures.WeilSheaf.MiddleExtension
import WeilConjectures.WeilSheaf.UpperStarLowerStar
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.DualIrreducible
import WeilConjectures.WeilSheaf.LisseDuality
import WeilConjectures.WeilSheaf.Bidual
import WeilConjectures.SixFunctors.ProEtale.Adic.Hom
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseBidual
import WeilConjectures.DeligneLaumon.AffineLine.DualNonexceptional
import WeilConjectures.DeligneLaumon.AffineLine.LinearCharacters
import WeilConjectures.DeligneLaumon.AffineLine.PunctualTransform
import WeilConjectures.WeilSheaf.UpperStarConstant
import WeilConjectures.WeilSheaf.TateTwistCohomology
import WeilConjectures.WeilSheaf.GeometricCoinvariants
import WeilConjectures.WeilSheaf.FourierTateTwist.ConstantTwist
import WeilConjectures.WeilSheaf.ConstantTwistCohomology
import WeilConjectures.WeilSheaf.FiniteEtale
import WeilConjectures.WeilSheaf.StalkTensor
import WeilConjectures.WeilSheaf.StalkInternalHom
import WeilConjectures.WeilSheaf.StalkTensorTrace
import WeilConjectures.CategoryTheory.Monoidal.Mod.TensorRegular

/-!
# Exceptional irreducible middle extensions map to a sheaf of kernel type: the proof

This module proves `Langlands.Henniart.Laumon.ExceptionalKernelMorphismStatement` (module
`Langlands.Correspondence.Laumon.FourierTypesExceptional`) as
`Langlands.Henniart.Laumon.exceptionalKernelMorphism`: an irreducible lisse Weil sheaf `F` on a
dense open `j : U ↪ 𝔸¹` with the geometric constituent `Lψ(a x)|_Ū` admits a closed point
datum `P` and a nonzero morphism of Weil sheaves `j_* F ⟶ π_*(i'^* Lψ(xx') ⊗ q^* E)`.

The route, following the Weil descent of the exceptional constituent in Laumon 1987, (1.4.2):

1. `exists_epi_linearCharacter`: the geometric sheaf `F̄` surjects onto `Lψ(a x)|_Ū`.
2. `exists_ne_zero_linearCharacter_kernelSheaf`: for the closed point datum of the parameter `a`
   with `E = ℚ̄_ℓ`, `Lψ(a x)|_Ū` is a direct summand of the geometric sheaf underlying the
   restricted kernel sheaf.
3. `exists_ne_zero_ihomConstantTwist`: a Frobenius eigenvector among the global sections of the
   internal hom turns the nonzero geometric composite into a nonzero Weil morphism
   `F ⟶ [ℚ̄_ℓ(b), j^* K_P]`, which `ihomConstantTwistIso` and `constantTwistKernelSheafIso`
   identify with a morphism into the restricted kernel sheaf of the datum with `E(b⁻¹)`.
4. `exists_ne_zero_directImage_of_ne_zero`: the kernel sheaf is lisse on the whole line
   (`FourierPointDatum.isLisse_kernelSheaf`), so the morphism extends to `j_* F`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- A nonzero morphism `F ⟶ j^* G` from the sheaf of a lisse datum to the restriction of a lisse
Weil sheaf `G` on the line gives a nonzero morphism `j_* F ⟶ G`. -/
theorem exists_ne_zero_directImage_of_ne_zero (D : WeilSheaf.LisseOnDenseOpen k ℓ)
    {G : WeilSheaf k ℓ (affineLine k)} (hG : G.IsLisse)
    (f : D.sheaf ⟶ (WeilSheaf.upperStar D.j).obj G) (hf : f ≠ 0) :
    ∃ g : D.directImage ⟶ G, g ≠ 0 := by
  have : SmoothOfRelativeDimension 1 (affineLine k ↘ Spec (CommRingCat.of k)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k))
  have hd : Dense (Set.range D.j.base) := D.j.denseRange
  have hu := hG.isIso_upperStarLowerStarAdjunction_unit_app D.j hd
  have hF : (WeilSheaf.lowerStar (k₀ := k) (l := ℓ) D.j).Faithful :=
    ((WeilSheaf.upperStarLowerStarAdjunction (k₀ := k) (l := ℓ) D.j).fullyFaithfulROfIsIsoCounit).faithful
  let u := asIso ((WeilSheaf.upperStarLowerStarAdjunction (k₀ := k) (l := ℓ) D.j).unit.app G)
  let g₀ : (WeilSheaf.lowerStar D.j).obj D.sheaf ⟶ G := (WeilSheaf.lowerStar D.j).map f ≫ u.inv
  have hg₀ : g₀ ≠ 0 := by
    intro h
    apply hf
    apply (WeilSheaf.lowerStar D.j).map_injective
    have e : (WeilSheaf.lowerStar D.j).map f = g₀ ≫ u.hom := by
      simp only [g₀, Category.assoc, Iso.inv_hom_id]
      exact (Category.comp_id _).symm
    rw [e, h, zero_comp, Functor.map_zero]
  exact ⟨g₀, hg₀⟩

open scoped ProEtale in
/-- **An exceptional irreducible lisse sheaf surjects geometrically onto its linear
Artin–Schreier constituent.** If `Lψ(a x)|_Ū` is a geometric constituent of the irreducible
lisse Weil sheaf `F` of `D`, it is a quotient of the geometric sheaf `F̄`. The dual `F^∨` is
irreducible lisse with the geometric constituent `Lψ⁻¹(a x)|_Ū`
(`ProEtale.IsAdicLisseSheaf.exists_constituent_of_constituent_dual`, with `F ≅ F^∨∨`), which is
therefore a subsheaf of `F̄^∨` (`WeilSheaf.IsIrreducibleLisse.exists_mono_of_isIrreducibleAdicLocalSystem`);
its transpose `F̄ ⟶ Lψ⁻¹(a x)^∨ ≅ Lψ(a x)` is an epimorphism
(`ProEtale.IsAdicLisseSheaf.epi_transpose`). -/
theorem exists_epi_linearCharacter (D : WeilSheaf.LisseOnDenseOpen k ℓ)
    (hD : D.sheaf.IsIrreducibleLisse) (ψ : AddChar k (PadicAlgCl ℓ)) {a : AlgebraicClosure k}
    (ha : D.sheaf.HasLinearArtinSchreierConstituent ψ a D.j) :
    ∃ p : D.sheaf.obj.carrier ⟶ D.linearCharacter ψ a, Epi p := by
  obtain ⟨B, i, p, hB, hi, hp⟩ := ha
  let jbar := Scheme.Hom.geometricFiberMap D.j (comp_over D.j (Spec (CommRingCat.of k)))
  let sa := affineLine.geometricSMul k a
  have hL (χ : AddChar k (PadicAlgCl ℓ)) :
      ProEtale.IsAdicLisseSheaf ((sa)^*ᵃ[ℓ].obj (artinSchreier χ 1).obj.carrier) :=
    ProEtale.IsAdicLisseSheaf.upperStar sa (isLisse_artinSchreier χ 1)
  -- the dual of `ℒ_{χ(a x)}|_Ū` is `ℒ_{χ⁻¹(a x)}|_Ū`
  have eDual (χ : AddChar k (PadicAlgCl ℓ)) :
      Nonempty ((ProEtale.AdicSheaf.ihom (D.linearCharacter χ a)).obj (ProEtale.AdicSheaf.unit ℓ _) ≅
        D.linearCharacter χ⁻¹ a) := by
    obtain ⟨E⟩ := nonempty_iso_dual_artinSchreier χ (1 : k)
    have := ProEtale.isIso_adicUpperStarDualComparison jbar (hL χ)
    have := ProEtale.isIso_adicUpperStarDualComparison sa (isLisse_artinSchreier χ 1)
    exact ⟨(asIso (ProEtale.adicUpperStarDualComparison ℓ jbar
        ((sa)^*ᵃ[ℓ].obj (artinSchreier χ 1).obj.carrier))).symm ≪≫
      (jbar)^*ᵃ[ℓ].mapIso ((asIso (ProEtale.adicUpperStarDualComparison ℓ sa
        (artinSchreier χ 1).obj.carrier)).symm ≪≫
        (sa)^*ᵃ[ℓ].mapIso ((ObjectProperty.ι _ ⋙ Endofunctor.IsoAlgebra.forget _).mapIso E))⟩
  have hF : ProEtale.IsAdicLisseSheaf D.sheaf.obj.carrier := D.lisse
  have hE : ProEtale.IsAdicLisseSheaf (D.sheaf.dual D.lisse).obj.carrier := D.lisse.dual
  let ebi : D.sheaf.obj.carrier ≅ (ProEtale.AdicSheaf.ihom (D.sheaf.dual D.lisse).obj.carrier).obj
      (ProEtale.AdicSheaf.unit ℓ _) :=
    (ObjectProperty.ι _ ⋙ Endofunctor.IsoAlgebra.forget _).mapIso
      (WeilSheaf.nonempty_iso_dual_dual D.sheaf D.lisse).some
  have : Mono (i ≫ ebi.hom) := mono_comp _ _
  obtain ⟨B', i', p', hB', hi', hp'⟩ := hE.exists_constituent_of_constituent_dual hB
    ((hL ψ).upperStar jbar) (i ≫ ebi.hom) p
  obtain ⟨e₁⟩ := eDual ψ
  have hirr := D.isIrreducibleAdicLocalSystem_linearCharacter ψ⁻¹ a
  have : Mono i' := hi'
  have : Epi (p' ≫ e₁.hom) := epi_comp _ _
  obtain ⟨m, hm⟩ := hD.dual.exists_mono_of_isIrreducibleAdicLocalSystem hirr hB' i' (p' ≫ e₁.hom)
  have hT := @ProEtale.IsAdicLisseSheaf.epi_transpose _ _ _ _ _ _ hirr.1 hF m hm
  obtain ⟨g, hg⟩ : ∃ g : D.sheaf.obj.carrier ⟶ (ProEtale.AdicSheaf.ihom
      (D.linearCharacter ψ⁻¹ a)).obj (ProEtale.AdicSheaf.unit ℓ _), Epi g := ⟨_, hT⟩
  obtain ⟨e₂⟩ := eDual ψ⁻¹
  rw [inv_inv] at e₂
  exact ⟨g ≫ e₂.hom, epi_comp _ _⟩

/-- A point of a scheme `Y` with values in a field `K`, for `Y` a finite disjoint union of copies of
`Spec K` through `t`, factors through one of the copies. -/
theorem exists_eq_comp_of_isIso_sigmaDesc {K : Type u} [Field K] {Y : Scheme.{u}} {n : ℕ}
    (t : Fin n → (Spec (CommRingCat.of K) ⟶ Y)) [IsIso (Sigma.desc t)]
    (s : Spec (CommRingCat.of K) ⟶ Y) :
    ∃ (m : Fin n) (e : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)), s = e ≫ t m := by
  let s' := s ≫ inv (Sigma.desc t)
  obtain ⟨m, x, hx⟩ := (sigmaOpenCover (fun _ : Fin n ↦ Spec (CommRingCat.of K))).exists_eq
    (s'.base (IsLocalRing.closedPoint K))
  change Fin n at m
  change Spec (CommRingCat.of K) at x
  change (Sigma.ι (fun _ : Fin n ↦ Spec (CommRingCat.of K)) m).base x = _ at hx
  have hrange : Set.range s'.base ⊆
      Set.range (Sigma.ι (fun _ : Fin n ↦ Spec (CommRingCat.of K)) m).base := by
    rintro _ ⟨y, rfl⟩
    have hy : y = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    exact ⟨x, by rw [hx, hy]⟩
  refine ⟨m, IsOpenImmersion.lift (Sigma.ι (fun _ : Fin n ↦ Spec (CommRingCat.of K)) m) s' hrange, ?_⟩
  rw [← Sigma.ι_comp_desc t m, ← Category.assoc, IsOpenImmersion.lift_fac]
  simp [s']

omit [Finite k] in
/-- `𝔸¹` over `k` has, for every `a ∈ k̄`, a reduced finite closed subscheme `Z` (the closed
point of parameter `a`) and a geometric point of `Z` over `k̄` whose coordinate in `𝔸¹` is `a`. -/
theorem exists_closedPoint_of_coord [Finite k] (a : AlgebraicClosure k) :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (CommRingCat.of k))) (i : Z ⟶ affineLine k)
      (_ : IsClosedImmersion i) (_ : i.IsOver (Spec (CommRingCat.of k)))
      (_ : IsFinite (Z ↘ Spec (CommRingCat.of k))) (_ : IsReduced Z)
      (s : Spec (.of (AlgebraicClosure k)) ⟶ (Z ↘ Spec (CommRingCat.of k)).geometricFiber),
      s ≫ (Z ↘ Spec (CommRingCat.of k)).geometricFiberToAlgebraicClosure = 𝟙 _ ∧
      affineLine.coordOfPoint (s ≫ (Z ↘ Spec (CommRingCat.of k)).geometricFiberProj ≫ i) = a := by
  classical
  -- the finite field `L = k(a)` and the `L`-point `g` of `𝔸¹` of coordinate `a`
  let L := IntermediateField.adjoin k {a}
  have : FiniteDimensional k L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have : Finite L := Module.finite_of_finite k
  let α : L := ⟨a, IntermediateField.mem_adjoin_simple_self k a⟩
  let pL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k L))
  let g : Spec (CommRingCat.of L) ⟶ affineLine k :=
    AffineSpace.homOfVector pL (fun _ ↦ (Scheme.ΓSpecIso (.of L)).inv.hom α)
  have hg : g ≫ (affineLine k ↘ Spec (CommRingCat.of k)) = pL := AffineSpace.homOfVector_over _ _
  set x := g.base (IsLocalRing.closedPoint L) with hx_def
  have hx : x ∈ (affineLine k).finitePoints :=
    Scheme.Hom.map_mem_finitePoints g (Scheme.Hom.mem_finitePoints_of_comp_eq_id (k := L)
      (𝟙 (Spec (CommRingCat.of L))) (𝟙 _) (Category.id_comp _) (IsLocalRing.closedPoint L))
  -- the reduced closed subscheme `Z` at `x`
  let C : TopologicalSpace.Closeds (affineLine k) :=
    ⟨{x}, (affineLine k).isClosed_singleton_of_mem_finitePoints hx⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hI : Set.range I.subschemeι.base = {x} := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp [I, C]
  let : I.subscheme.Over (Spec (CommRingCat.of k)) :=
    ⟨I.subschemeι ≫ affineLine k ↘ Spec (CommRingCat.of k)⟩
  have : I.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  have hfin : Finite I.subscheme := by
    have : Finite (Set.range I.subschemeι.base) := by rw [hI]; infer_instance
    exact Finite.of_equiv _ (Equiv.ofInjective _ I.subschemeι.isClosedEmbedding.injective).symm
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (CommRingCat.of k)) :=
    show LocallyOfFiniteType (I.subschemeι ≫ affineLine k ↘ _) from inferInstance
  have : LocallyQuasiFinite (I.subscheme ↘ Spec (CommRingCat.of k)) :=
    .of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  have : IsFinite (I.subscheme ↘ Spec (CommRingCat.of k)) := IsFinite.of_locallyQuasiFinite _
  -- `g` factors through `Z`
  have hker : I.subschemeι.ker ≤ g.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← Category.id_comp g, Scheme.Hom.ker_comp,
      Scheme.Hom.ker_eq_bot_of_isIso, ← Scheme.nilradical_eq_bot,
      ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal]
    refine Scheme.IdealSheafData.vanishingIdeal_antimono ?_
    rw [TopologicalSpace.Closeds.closure_le]
    rintro _ ⟨y, -, rfl⟩
    have : y = IsLocalRing.closedPoint L := Subsingleton.elim _ _
    simp [C, this, hx_def]
  let z := IsClosedImmersion.lift I.subschemeι g hker
  have hz : z ≫ I.subschemeι = g := IsClosedImmersion.lift_fac _ _ _
  -- the geometric point of `Z` over the inclusion `L ⊆ k̄`
  let ι : CommRingCat.of L ⟶ CommRingCat.of (AlgebraicClosure k) :=
    CommRingCat.ofHom (algebraMap L (AlgebraicClosure k))
  have hw : (Spec.map ι ≫ z) ≫ (I.subscheme ↘ Spec (CommRingCat.of k)) =
      𝟙 _ ≫ (Scheme.specAlgebraicClosure k).hom := by
    change (Spec.map ι ≫ z) ≫ I.subschemeι ≫ affineLine k ↘ Spec (CommRingCat.of k) = _
    rw [Category.assoc, reassoc_of% hz, hg, Category.id_comp, ← Spec.map_comp]
    rfl
  let s₀ : Spec (.of (AlgebraicClosure k)) ⟶
      (I.subscheme ↘ Spec (CommRingCat.of k)).geometricFiber :=
    pullback.lift (Spec.map ι ≫ z) (𝟙 (Scheme.specAlgebraicClosure k).left) hw
  have hsnd : s₀ ≫ (I.subscheme ↘ Spec (CommRingCat.of k)).geometricFiberToAlgebraicClosure =
      𝟙 _ := pullback.lift_snd _ _ _
  have hfst : s₀ ≫ (I.subscheme ↘ Spec (CommRingCat.of k)).geometricFiberProj = Spec.map ι ≫ z :=
    pullback.lift_fst _ _ _
  refine ⟨I.subscheme, inferInstance, I.subschemeι, inferInstance, inferInstance, inferInstance,
    inferInstance, s₀, hsnd, ?_⟩
  rw [← Category.assoc, hfst, Category.assoc, hz]
  simp only [affineLine.coordOfPoint, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, g,
    AffineSpace.homOfVector_appTop_coord]
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
  simp [ι, α]

open scoped ProEtale in
/-- A split monomorphism `Lψ(a x) ⟶ Ḡ` of geometric sheaves on the line restricts to a nonzero
morphism `Lψ(a x)|_Ū ⟶ (j^* G)‾`. -/
theorem exists_ne_zero_of_splitMono (D : WeilSheaf.LisseOnDenseOpen k ℓ)
    (ψ : AddChar k (PadicAlgCl ℓ)) (a : AlgebraicClosure k) (G : WeilSheaf k ℓ (affineLine k))
    (g : (affineLine.geometricSMul k a)^*ᵃ[ℓ].obj (artinSchreier ψ 1).obj.carrier ⟶ G.obj.carrier)
    (r : G.obj.carrier ⟶ (affineLine.geometricSMul k a)^*ᵃ[ℓ].obj (artinSchreier ψ 1).obj.carrier)
    (hgr : g ≫ r = 𝟙 _) :
    ∃ f : D.linearCharacter ψ a ⟶ ((WeilSheaf.upperStar D.j).obj G).obj.carrier, f ≠ 0 := by
  let jbar := Scheme.Hom.geometricFiberMap D.j (comp_over D.j (Spec (CommRingCat.of k)))
  refine ⟨(jbar)^*ᵃ[ℓ].map g ≫ eqToHom (WeilSheaf.upperStar_obj_obj_carrier D.j G).symm,
    fun h ↦ ?_⟩
  have h' : (jbar)^*ᵃ[ℓ].map g = 0 :=
    (cancel_mono (eqToHom (WeilSheaf.upperStar_obj_obj_carrier D.j G).symm)).1
      (by rw [h, zero_comp])
  apply (D.isIrreducibleAdicLocalSystem_linearCharacter ψ a).2.1
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (D.linearCharacter ψ a) = (jbar)^*ᵃ[ℓ].map (g ≫ r) := by
        rw [hgr, CategoryTheory.Functor.map_id]
    _ = 0 := by rw [Functor.map_comp, h', zero_comp]

/-- For the constant Weil sheaf `E = ℚ̄_ℓ` on `Z`, the kernel sheaf `π_*(i'^* Lψ(xx') ⊗ q^* E)` of
a closed point datum is `π_*(i'^* Lψ(xx'))`: `q^* ℚ̄_ℓ = ℚ̄_ℓ` and `L ⊗ ℚ̄_ℓ = (L^∨)^∨ ≅ L` for
the lisse sheaf `L = i'^* Lψ(xx')`. -/
theorem nonempty_kernelSheaf_iso_of_iso_adicConstant (P : FourierPointDatum k ℓ)
    (ψ : AddChar k (PadicAlgCl ℓ)) (e : P.sheaf ≅ WeilSheaf.adicConstant k ℓ P.Z) :
    Nonempty (P.kernelSheaf ψ ≅ (WeilSheaf.lowerStar P.π).obj
      ((WeilSheaf.upperStar P.i').obj (fourierKernel ψ))) := by
  let K' := (WeilSheaf.upperStar P.i').obj (fourierKernel (l := ℓ) ψ)
  have hK' : K'.IsLisse := ProEtale.IsAdicLisseSheaf.upperStar _ (isLisse_fourierKernel ψ)
  let eq₀ : (WeilSheaf.upperStar P.q).obj P.sheaf ≅ WeilSheaf.adicConstant k ℓ P.X' :=
    (WeilSheaf.upperStar P.q).mapIso e ≪≫ WeilSheaf.upperStarAdicConstantIso P.q
  let eH₁ : K'.tensorObj ((WeilSheaf.upperStar P.q).obj P.sheaf) hK' ≅
      (K'.dual hK').dual hK'.dual :=
    ObjectProperty.isoMk _ (ProEtaleWeilSheaf.ihomMapIsoRight _ ((ObjectProperty.ι _).mapIso eq₀))
  exact ⟨(WeilSheaf.lowerStar P.π).mapIso
    (eH₁ ≪≫ (WeilSheaf.nonempty_iso_dual_dual K' hK').some.symm)⟩

set_option backward.isDefEq.respectTransparency false in
open scoped ProEtale in
/-- **The summand `Lψ(a x)` of `π_*(i'^* Lψ(xx'))`.** For a closed point datum and a geometric
point `s` of `Z` over `k̄` whose coordinate in `𝔸¹` is `a`, the geometric sheaf underlying
`π_*(i'^* Lψ(xx'))` is the direct sum of the restrictions of `Lψ(xx')` to the lines `{b} × 𝔸¹`
over the geometric points of `Z` of coordinates `b`, and the summand of `s` is `Lψ(a x)`: it is
a direct summand, so it admits a split monomorphism into this sheaf. -/
theorem exists_splitMono_lowerStar_fourierKernel (P : FourierPointDatum k ℓ)
    [IsFinite (P.Z ↘ Spec (CommRingCat.of k))] [IsReduced P.Z] (ψ : AddChar k (PadicAlgCl ℓ)) (a : AlgebraicClosure k)
    (s : Spec (.of (AlgebraicClosure k)) ⟶ (P.Z ↘ Spec (CommRingCat.of k)).geometricFiber)
    (hs : s ≫ (P.Z ↘ Spec (CommRingCat.of k)).geometricFiberToAlgebraicClosure = 𝟙 _)
    (hcoord : affineLine.coordOfPoint
      (s ≫ (P.Z ↘ Spec (CommRingCat.of k)).geometricFiberProj ≫ P.i) = a) :
    ∃ (g : (affineLine.geometricSMul k a)^*ᵃ[ℓ].obj (artinSchreier ψ 1).obj.carrier ⟶
        ((WeilSheaf.lowerStar P.π).obj
          ((WeilSheaf.upperStar P.i').obj (fourierKernel ψ))).obj.carrier)
      (r : ((WeilSheaf.lowerStar P.π).obj
          ((WeilSheaf.upperStar P.i').obj (fourierKernel ψ))).obj.carrier ⟶
        (affineLine.geometricSMul k a)^*ᵃ[ℓ].obj (artinSchreier ψ 1).obj.carrier),
      g ≫ r = 𝟙 _ := by
  let K' := (WeilSheaf.upperStar P.i').obj (fourierKernel (l := ℓ) ψ)
  have hP : IsPullback P.q P.π (P.Z ↘ Spec (CommRingCat.of k))
      (affineLine k ↘ Spec (CommRingCat.of k)) := by
    have := P.isPullback.paste_vert
      (IsPullback.of_hasPullback (affineLine k ↘ Spec (CommRingCat.of k))
        (affineLine k ↘ Spec (CommRingCat.of k)))
    rw [comp_over] at this
    exact P.comp_snd ▸ this
  -- the decomposition of `π̄_* (i'^* K)‾` along the geometric points of `Z`
  obtain ⟨n, t, ht, hiso⟩ :=
    exists_isIso_sigmaDesc_geometricFiber_of_isFinite (P.Z ↘ Spec (CommRingCat.of k))
  have hπS : P.π ≫ affineLine k ↘ Spec (CommRingCat.of k) = P.X' ↘ Spec (CommRingCat.of k) :=
    comp_over _ _
  have hqS : P.q ≫ P.Z ↘ Spec (CommRingCat.of k) = P.X' ↘ Spec (CommRingCat.of k) :=
    hP.w.trans hπS
  have hP' : IsPullback (Scheme.Hom.geometricFiberMap P.q hqS)
      (Scheme.Hom.geometricFiberMap P.π hπS)
      (P.Z ↘ Spec (CommRingCat.of k)).geometricFiberToAlgebraicClosure
      (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiberToAlgebraicClosure := by
    refine IsPullback.of_right (h₁₂ := (P.Z ↘ Spec (CommRingCat.of k)).geometricFiberProj)
      (h₂₂ := (Scheme.specAlgebraicClosure k).hom) (v₁₃ := P.Z ↘ Spec (CommRingCat.of k))
      ?_ (by simp) (IsPullback.of_hasPullback _ _)
    rw [Scheme.Hom.geometricFiberMap_comp_geometricFiberProj,
      ← Scheme.Hom.geometricFiber_condition]
    exact (Scheme.Hom.isPullback_geometricFiberMap _ hπS).flip.paste_horiz hP
  have := FinitaryPreExtensive.isIso_sigmaDesc_isPullback_lift hP' t ht
  set σ : Fin n → ((affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber ⟶
      (P.X' ↘ Spec (CommRingCat.of k)).geometricFiber) := fun m ↦
    hP'.lift ((affineLine k ↘ Spec (CommRingCat.of k)).geometricFiberToAlgebraicClosure ≫ t m)
      (𝟙 _) (by simp [ht])
  obtain ⟨e₁⟩ := ProEtale.nonempty_adicLowerStar_iso_biproduct_of_isIso_sigmaDesc σ
    (Scheme.Hom.geometricFiberMap _ hπS) (fun m ↦ hP'.lift_snd _ _ _) K'.obj.carrier
  -- the geometric point `s` of coordinate `a` is one of the `t m`
  obtain ⟨m₀, e, he⟩ := exists_eq_comp_of_isIso_sigmaDesc t s
  have he' : e = 𝟙 _ := by
    have := hs
    rw [he, Category.assoc, ht] at this
    simpa using this
  rw [he', Category.id_comp] at he
  -- the summand of `t m₀` is `Lψ(a x)`
  have hsq : σ m₀ ≫ Scheme.Hom.geometricFiberMap P.q hqS =
      (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiberToAlgebraicClosure ≫ t m₀ :=
    hP'.lift_fst _ _ _
  have hw : P.i' ≫ affinePlane.fst k = P.q ≫ P.i := P.isPullback.w.symm
  have hgπ : ∀ h : (P.i' ≫ affinePlane.snd k) ≫ affineLine k ↘ Spec (CommRingCat.of k) =
      P.X' ↘ Spec (CommRingCat.of k),
      Scheme.Hom.geometricFiberMap (P.i' ≫ affinePlane.snd k) h =
        Scheme.Hom.geometricFiberMap P.π hπS := by
    have key : ∀ (f g : P.X' ⟶ affineLine k) (_ : f = g)
        (h₁ : f ≫ affineLine k ↘ Spec (CommRingCat.of k) = P.X' ↘ Spec (CommRingCat.of k))
        (h₂ : g ≫ affineLine k ↘ Spec (CommRingCat.of k) = P.X' ↘ Spec (CommRingCat.of k)),
        Scheme.Hom.geometricFiberMap f h₁ = Scheme.Hom.geometricFiberMap g h₂ := by
      rintro f g rfl _ _; rfl
    exact fun h ↦ key _ _ P.comp_snd _ _
  have hmul := geometricFiberMap_mul_eq_geometricSMul P.i P.q P.i' hw (t m₀) (σ m₀) hsq
    (by rw [hgπ]; exact hP'.lift_snd _ _ _)
  rw [← he, hcoord] at hmul
  let ig := Scheme.Hom.geometricFiberMap P.i' (comp_over P.i' (Spec (CommRingCat.of k)))
  let mg := Scheme.Hom.geometricFiberMap (affineSpacePair.pairing PUnit.{u + 1} k)
    (comp_over (affineSpacePair.pairing PUnit.{u + 1} k) (Spec (CommRingCat.of k)))
  have hcomp : (σ m₀ ≫ ig) ≫ mg = affineLine.geometricSMul k a := by
    rw [Category.assoc, ← Scheme.Hom.geometricFiberMap_comp]
    simpa only [affineSpacePair.pairing_punit] using hmul
  let A := (artinSchreier ψ 1).obj.carrier
  let eL : (σ m₀)^*ᵃ[ℓ].obj K'.obj.carrier ≅ (affineLine.geometricSMul k a)^*ᵃ[ℓ].obj A :=
    ((ProEtale.adicUpperStarComp ℓ (σ m₀) ig).app ((mg)^*ᵃ[ℓ].obj A)).symm ≪≫
      ((ProEtale.adicUpperStarComp ℓ (σ m₀ ≫ ig) mg).app A).symm ≪≫
      (ProEtale.adicUpperStarCongr ℓ hcomp).app A
  let eπ := eqToIso (WeilSheaf.lowerStar_obj_obj_carrier P.π K').symm
  refine ⟨eL.inv ≫ biproduct.ι (fun m ↦ (σ m)^*ᵃ[ℓ].obj K'.obj.carrier) m₀ ≫ e₁.inv ≫ eπ.hom,
    eπ.inv ≫ e₁.hom ≫ biproduct.π (fun m ↦ (σ m)^*ᵃ[ℓ].obj K'.obj.carrier) m₀ ≫ eL.hom, ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    biproduct.ι_π_self_assoc, Iso.inv_hom_id]

/-- **The closed point datum of a parameter.** For `a ∈ k̄` there is a closed point datum whose
closed subscheme `Z` is the reduced closed point of `𝔸¹` of parameter `a`, with the constant Weil
sheaf `E = ℚ̄_ℓ` on `Z`, and a geometric point of `Z` over `k̄` whose coordinate is `a`. -/
theorem exists_fourierPointDatum_of_coord (a : AlgebraicClosure k) :
    ∃ (P : FourierPointDatum k ℓ) (_ : Nonempty (P.sheaf ≅ WeilSheaf.adicConstant k ℓ P.Z))
      (_ : IsFinite (P.Z ↘ Spec (CommRingCat.of k))) (_ : IsReduced P.Z)
      (s : Spec (.of (AlgebraicClosure k)) ⟶ (P.Z ↘ Spec (CommRingCat.of k)).geometricFiber),
      s ≫ (P.Z ↘ Spec (CommRingCat.of k)).geometricFiberToAlgebraicClosure = 𝟙 _ ∧
      affineLine.coordOfPoint
        (s ≫ (P.Z ↘ Spec (CommRingCat.of k)).geometricFiberProj ≫ P.i) = a := by
  obtain ⟨Z, _, i, _, _, _, _, s, hs, hcoord⟩ := exists_closedPoint_of_coord (k := k) a
  -- the product `X' = Z × 𝔸¹`
  let X' := pullback i (affinePlane.fst k)
  let q : X' ⟶ Z := pullback.fst i (affinePlane.fst k)
  let i' : X' ⟶ affinePlane k := pullback.snd i (affinePlane.fst k)
  let : X'.Over (Spec (CommRingCat.of k)) := ⟨i' ≫ affinePlane k ↘ Spec (CommRingCat.of k)⟩
  have : i'.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  have : q.IsOver (Spec (CommRingCat.of k)) := ⟨by
    change q ≫ Z ↘ Spec (CommRingCat.of k) = i' ≫ affinePlane.fst k ≫ _
    rw [← comp_over i (Spec (CommRingCat.of k)), ← Category.assoc, pullback.condition,
      Category.assoc]⟩
  let π : X' ⟶ affineLine k := i' ≫ affinePlane.snd k
  have hP : IsPullback q π (Z ↘ Spec (CommRingCat.of k))
      (affineLine k ↘ Spec (CommRingCat.of k)) := by
    have := (IsPullback.of_hasPullback i (affinePlane.fst k)).paste_vert
      (IsPullback.of_hasPullback (affineLine k ↘ Spec (CommRingCat.of k))
        (affineLine k ↘ Spec (CommRingCat.of k)))
    rwa [comp_over] at this
  have : IsFinite π := MorphismProperty.of_isPullback hP inferInstance
  have : LocallyOfFiniteType (X' ↘ Spec (CommRingCat.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (i' ≫ _))
  let P : FourierPointDatum k ℓ :=
    { Z := Z, X' := X', i := i, q := q, i' := i', π := π, comp_snd := rfl,
      isPullback := IsPullback.of_hasPullback i (affinePlane.fst k),
      sheaf := WeilSheaf.adicConstant k ℓ Z }
  exact ⟨P, ⟨Iso.refl _⟩, inferInstanceAs (IsFinite (Z ↘ Spec (CommRingCat.of k))),
    inferInstanceAs (IsReduced Z), s, hs, hcoord⟩

/-- **The linear character `Lψ(a x)` maps into the kernel sheaf of its closed point.** For the
closed point datum of parameter `a ∈ k̄` with `E = ℚ̄_ℓ`
(`exists_fourierPointDatum_of_coord`), the character `Lψ(a x)` is a direct summand of the
geometric sheaf underlying `π_*(i'^* Lψ(xx') ⊗ q^* E) ≅ π_*(i'^* Lψ(xx'))`, so its restriction to
`Ū` maps nonzero to the geometric sheaf underlying the restriction of the kernel sheaf to `U`. -/
theorem exists_ne_zero_linearCharacter_kernelSheaf (D : WeilSheaf.LisseOnDenseOpen k ℓ)
    (ψ : AddChar k (PadicAlgCl ℓ)) (a : AlgebraicClosure k) :
    ∃ (P : FourierPointDatum k ℓ) (_ : IsFinite (P.Z ↘ Spec (CommRingCat.of k)))
      (_ : IsReduced P.Z) (f : D.linearCharacter ψ a ⟶
        ((WeilSheaf.upperStar D.j).obj (P.kernelSheaf ψ)).obj.carrier), f ≠ 0 := by
  obtain ⟨P, ⟨eE⟩, hfin, hred, s, hs, hcoord⟩ :=
    exists_fourierPointDatum_of_coord (k := k) (ℓ := ℓ) a
  obtain ⟨g, r, hgr⟩ := exists_splitMono_lowerStar_fourierKernel P ψ a s hs hcoord
  obtain ⟨e⟩ := nonempty_kernelSheaf_iso_of_iso_adicConstant P ψ eE
  let ec := (ObjectProperty.ι _ ⋙ Endofunctor.IsoAlgebra.forget _).mapIso e
  exact ⟨P, hfin, hred, exists_ne_zero_of_splitMono D ψ a (P.kernelSheaf ψ) (g ≫ ec.inv)
    (ec.hom ≫ r)
    ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (ec.inv_hom_id_assoc r)).trans hgr))⟩

section Transpose

open MonoidalCategory Functor.LaxMonoidal
open scoped ProEtale

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]

omit [Fact (ringChar k ≠ ℓ)] in
set_option backward.isDefEq.respectTransparency false in
/-- The evaluation `[P, N] ⊗ P ⟶ N` after the Weil structure of `[P, N]`, in terms of the
Frobenius pullback of the evaluation (`AlgebraicGeometry.ProEtaleWeilSheaf.ihom_evaluation_str`). -/
lemma ihomStr_whiskerRight_evaluation (P N : ProEtaleWeilSheaf k ℓ X) :
    (ProEtaleWeilSheaf.ihom k ℓ X P N).str.hom.hom ▷ P.carrier.X ≫
        Mod.evaluation P.carrier N.carrier =
      _ ◁ P.str.inv.hom ≫
        μ ((X ↘ Spec (CommRingCat.of k)).geometricGaloisFrobenius.asIso.inv)_*[
            WeilCoefficients.{u} ℓ]
          ((ProEtale.AdicSheaf.ihom P.carrier).obj N.carrier).X P.carrier.X ≫
        ((X ↘ Spec (CommRingCat.of k)).geometricGaloisFrobenius.asIso.inv)_*[_].map
          (Mod.evaluation P.carrier N.carrier) ≫ N.str.hom.hom := by
  have hφ : P.str.inv.hom ≫ P.str.hom.hom = 𝟙 _ := congrArg Mod.Hom.hom P.str.inv_hom_id
  rw [← ProEtaleWeilSheaf.ihom_evaluation_str P N, tensorHom_def', Category.assoc]
  erw [← MonoidalCategory.whiskerLeft_comp_assoc, hφ]
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **Transposition of morphisms into internal homs of pro-étale Weil sheaves.** The transpose
`M ⟶ [P, N]`, `m ↦ (p ↦ v(p)(m))`, of a morphism `v : P ⟶ [M, N]`: the transpose
`CategoryTheory.Mod.transpose` of the underlying morphism of sheaves, which is compatible with
the Weil structures since the evaluations `[M, N] ⊗ M ⟶ N` and `[P, N] ⊗ P ⟶ N` are. -/
noncomputable def ihomTranspose {M P N : ProEtaleWeilSheaf k ℓ X}
    (v : P ⟶ ProEtaleWeilSheaf.ihom k ℓ X M N) : M ⟶ ProEtaleWeilSheaf.ihom k ℓ X P N :=
  ObjectProperty.homMk
    ⟨Mod.transpose v.hom.f, Mod.uncurryHom_injective
      (Functor.LaxBraided.whiskerRight_evaluation_comm_of_transpose
        ((X ↘ Spec (CommRingCat.of k)).geometricGaloisFrobenius.asIso.inv)_*[
          WeilCoefficients.{u} ℓ]
        (Mod.uncurryHom_transpose v.hom.f) (congrArg Mod.Hom.hom v.hom.h)
        (congrArg Mod.Hom.hom P.str.inv_hom_id) (ProEtaleWeilSheaf.ihom_evaluation_str M N)
        (ihomStr_whiskerRight_evaluation P N))⟩

omit [Fact (ringChar k ≠ ℓ)] in
set_option backward.isDefEq.respectTransparency false in
/-- The transpose of a nonzero morphism into an internal hom is nonzero. -/
lemma ihomTranspose_ne_zero {M P N : ProEtaleWeilSheaf k ℓ X}
    (v : P ⟶ ProEtaleWeilSheaf.ihom k ℓ X M N) (hv : v ≠ 0) : ihomTranspose v ≠ 0 := by
  intro h
  have h1 : Mod.transpose v.hom.f = 0 := congrArg (fun f ↦ f.hom.f) h
  exact hv (ObjectProperty.hom_ext _
    (Endofunctor.Algebra.Hom.ext ((Mod.transpose_eq_zero_iff _).1 h1)))

end Transpose

set_option backward.isDefEq.respectTransparency false in
/-- **A nonzero geometric morphism gives a nonzero Weil morphism up to a constant twist.** For
a lisse datum `D` and a Weil sheaf `M` on `U`, a nonzero morphism `F̄ ⟶ M̄` of the underlying
geometric sheaves is a nonzero global section of `𝓗om(F̄, M̄)`; a Frobenius eigenvector of the
global sections of the Weil sheaf `[F, M]`, of eigenvalue `b`, is a nonzero morphism of Weil
sheaves `ℚ̄_ℓ(b) ⟶ [F, M]` (`AlgebraicGeometry.WeilSheaf.homOfGlobalSection`), whose transpose is
a nonzero morphism `F ⟶ [ℚ̄_ℓ(b), M]`. -/
theorem exists_ne_zero_ihomConstantTwist (D : WeilSheaf.LisseOnDenseOpen k ℓ)
    (M : WeilSheaf k ℓ D.U) (φ : D.sheaf.obj.carrier ⟶ M.obj.carrier) (hφ : φ ≠ 0) :
    ∃ (b : (PadicAlgCl ℓ)ˣ) (g : D.sheaf.obj ⟶ ProEtaleWeilSheaf.ihom k ℓ D.U
      ((WeilSheaf.adicConstant k ℓ D.U).constantTwist b).obj M.obj), g ≠ 0 := by
  let G := WeilSheaf.ihom D.sheaf D.lisse M
  let v := φ ≫ Mod.ihomRegularIso.inv.app M.obj.carrier
  have hv : v ≠ 0 := fun h ↦ hφ (by
    have e : φ = v ≫ Mod.ihomRegularIso.hom.app M.obj.carrier := by
      simp only [v, Category.assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id φ).symm
    rw [e, h, zero_comp])
  let w : ProEtale.AdicSheaf.unit ℓ _ ⟶ G.obj.carrier := Mod.transpose v
  have hw : w ≠ 0 := fun h ↦ hv ((Mod.transpose_eq_zero_iff v).1 h)
  have : Nontrivial G.globalSections.carrier := by
    refine ⟨⟨ProEtale.globalSectionOfModHom w, 0, fun h ↦ hw ?_⟩⟩
    refine (ProEtale.bijective_globalSectionOfModHom G.obj.carrier).1 (h.trans ?_)
    rw [ProEtale.globalSectionOfModHom_eq]
    erw [Mod.zero_hom, Functor.map_zero]
    rfl
  -- a Frobenius eigenvector `a` with eigenvalue `β`
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue G.globalSections.frobeniusEnd
  obtain ⟨a, ha⟩ := hβ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at ha
  obtain ⟨ha, ha₀⟩ := ha
  have hβ₀ : β ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact ha₀ (G.globalSections.frobenius.injective (ha.trans (map_zero _).symm))
  let b := Units.mk0 β hβ₀
  let u := WeilSheaf.homOfGlobalSection G b a ha
  have hu : u ≠ 0 := WeilSheaf.homOfGlobalSection_ne_zero G b a ha ha₀
  refine ⟨b, ihomTranspose (M := D.sheaf.obj) (N := M.obj) u.hom, ihomTranspose_ne_zero _
    fun h ↦ hu (ObjectProperty.hom_ext _ h)⟩

/-- `𝓗om(ℚ̄_ℓ(b), M) ≅ M(b⁻¹)` as pro-étale Weil sheaves. -/
noncomputable def ihomConstantTwistIso {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (b : (PadicAlgCl ℓ)ˣ) (M : ProEtaleWeilSheaf k ℓ X) :
    ProEtaleWeilSheaf.ihom k ℓ X ((WeilSheaf.adicConstant k ℓ X).constantTwist b).obj M ≅
      (ProEtaleWeilSheaf.constantTwist k ℓ X b⁻¹).obj M :=
  ProEtaleWeilSheaf.ihomMapIsoLeft
      (WeilSheaf.constantTwistObjIso (WeilSheaf.adicConstant k ℓ X) b).symm M ≪≫
    ProEtaleWeilSheaf.ihomConstantTwistLeftIso _ M b ≪≫
    (ProEtaleWeilSheaf.constantTwist k ℓ X b⁻¹).mapIso (ProEtaleWeilSheaf.ihomAdicConstantIso M)

/-- The pro-étale Weil sheaf underlying the pullback of a Weil sheaf is the pullback of its
underlying pro-étale Weil sheaf. -/
noncomputable def upperStarObjIso {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [Y.Over (Spec (CommRingCat.of k))] (φ : X ⟶ Y) [φ.IsOver (Spec (CommRingCat.of k))]
    (E : WeilSheaf k ℓ Y) :
    ((WeilSheaf.upperStar φ).obj E).obj ≅ (ProEtaleWeilSheaf.upperStar k ℓ φ).obj E.obj :=
  Iso.refl _

/-- The pro-étale Weil sheaf underlying the pushforward of a Weil sheaf is the pushforward of
its underlying pro-étale Weil sheaf. -/
noncomputable def lowerStarObjIso {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [Y.Over (Spec (CommRingCat.of k))] (φ : X ⟶ Y) [φ.IsOver (Spec (CommRingCat.of k))]
    [QuasiCompact φ] [QuasiSeparated φ] [LocallyOfFiniteType φ]
    [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k))] (E : WeilSheaf k ℓ X) :
    ((WeilSheaf.lowerStar φ).obj E).obj ≅ (ProEtaleWeilSheaf.lowerStar k ℓ φ).obj E.obj :=
  Iso.refl _

/-- The pro-étale Weil sheaf `π_* [(i'^* Lψ(xx'))^∨, q^* E]` on `𝔸¹` built from maps
`π : X' ⟶ 𝔸¹`, `i' : X' ⟶ 𝔸²`, `q : X' ⟶ Z` and a pro-étale Weil sheaf `E` on `Z`. For a closed
point datum it is the pro-étale Weil sheaf underlying the kernel sheaf
`π_*(i'^* Lψ(xx') ⊗ q^* E)` (`FourierPointDatum.kernelSheafObjIso`), the tensor product of
`AlgebraicGeometry.WeilSheaf.tensorObj` being the internal hom out of the dual. -/
noncomputable def kernelObj {Z X' : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
    [X'.Over (Spec (CommRingCat.of k))]
    (π : X' ⟶ affineLine k) [π.IsOver (Spec (CommRingCat.of k))]
    (i' : X' ⟶ affinePlane k) [i'.IsOver (Spec (CommRingCat.of k))]
    (q : X' ⟶ Z) [q.IsOver (Spec (CommRingCat.of k))]
    (ψ : AddChar k (PadicAlgCl ℓ)) (E : ProEtaleWeilSheaf k ℓ Z) :
    ProEtaleWeilSheaf k ℓ (affineLine k) :=
  (ProEtaleWeilSheaf.lowerStar k ℓ π).obj
    (ProEtaleWeilSheaf.ihom k ℓ X'
      (((WeilSheaf.upperStar i').obj (fourierKernel ψ)).dual
        (ProEtale.IsAdicLisseSheaf.upperStar _ (isLisse_fourierKernel ψ))).obj
      ((ProEtaleWeilSheaf.upperStar k ℓ q).obj E))

/-- Constant twists commute with `kernelObj`: `(π_* [A, q^* E])(c) ≅ π_* [A, q^* (E(c))]`, since
they commute with pushforwards, pullbacks and internal homs out of a fixed sheaf. -/
noncomputable def kernelObjConstantTwistIso {Z X' : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
    [X'.Over (Spec (CommRingCat.of k))]
    (π : X' ⟶ affineLine k) [π.IsOver (Spec (CommRingCat.of k))]
    (i' : X' ⟶ affinePlane k) [i'.IsOver (Spec (CommRingCat.of k))]
    (q : X' ⟶ Z) [q.IsOver (Spec (CommRingCat.of k))]
    (ψ : AddChar k (PadicAlgCl ℓ)) (E : ProEtaleWeilSheaf k ℓ Z) (c : (PadicAlgCl ℓ)ˣ) :
    (ProEtaleWeilSheaf.constantTwist k ℓ (affineLine k) c).obj (kernelObj π i' q ψ E) ≅
      kernelObj π i' q ψ ((ProEtaleWeilSheaf.constantTwist k ℓ Z c).obj E) :=
  ((ProEtaleWeilSheaf.constantTwistCompLowerStarIso k ℓ π c).app _).symm ≪≫
    (ProEtaleWeilSheaf.lowerStar k ℓ π).mapIso
      ((ProEtaleWeilSheaf.ihomConstantTwistRightIso _ _ c).symm ≪≫
        ProEtaleWeilSheaf.ihomMapIsoRight _
          ((ProEtaleWeilSheaf.constantTwistCompUpperStarIso k ℓ q c).app E).symm)

/-- `kernelObj` is functorial in the sheaf `E` for isomorphisms. -/
noncomputable def kernelObjMapIso {Z X' : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
    [X'.Over (Spec (CommRingCat.of k))]
    (π : X' ⟶ affineLine k) [π.IsOver (Spec (CommRingCat.of k))]
    (i' : X' ⟶ affinePlane k) [i'.IsOver (Spec (CommRingCat.of k))]
    (q : X' ⟶ Z) [q.IsOver (Spec (CommRingCat.of k))]
    (ψ : AddChar k (PadicAlgCl ℓ)) {E E' : ProEtaleWeilSheaf k ℓ Z} (e : E ≅ E') :
    kernelObj π i' q ψ E ≅ kernelObj π i' q ψ E' :=
  (ProEtaleWeilSheaf.lowerStar k ℓ π).mapIso
    (ProEtaleWeilSheaf.ihomMapIsoRight _ ((ProEtaleWeilSheaf.upperStar k ℓ q).mapIso e))

/-- The pro-étale Weil sheaf underlying the kernel sheaf `π_*(i'^* Lψ(xx') ⊗ q^* E)` of a closed
point datum is `kernelObj π i' q ψ E`. -/
noncomputable def FourierPointDatum.kernelSheafObjIso (P : FourierPointDatum k ℓ)
    (ψ : AddChar k (PadicAlgCl ℓ)) :
    (P.kernelSheaf ψ).obj ≅ kernelObj P.π P.i' P.q ψ P.sheaf.obj :=
  lowerStarObjIso P.π _ ≪≫
    (ProEtaleWeilSheaf.lowerStar k ℓ P.π).mapIso
      (ProEtaleWeilSheaf.ihomMapIsoRight _ (upperStarObjIso P.q P.sheaf))

/-- **The constant twist of a kernel sheaf.** For a closed point datum `P` and a Weil sheaf `E`
on `Z` whose underlying pro-étale Weil sheaf is the constant twist by `c` of that of the sheaf of
`P`, the constant twist by `c` of the kernel sheaf of `P` is the kernel sheaf of the datum `P`
with its sheaf replaced by `E`, as pro-étale Weil sheaves. -/
noncomputable def FourierPointDatum.constantTwistKernelSheafObjIso (P : FourierPointDatum k ℓ)
    (ψ : AddChar k (PadicAlgCl ℓ)) (c : (PadicAlgCl ℓ)ˣ) (E : WeilSheaf k ℓ P.Z)
    (e : (ProEtaleWeilSheaf.constantTwist k ℓ P.Z c).obj P.sheaf.obj ≅ E.obj) :
    (ProEtaleWeilSheaf.constantTwist k ℓ (affineLine k) c).obj (P.kernelSheaf ψ).obj ≅
      (({ P with sheaf := E } : FourierPointDatum k ℓ).kernelSheaf ψ).obj :=
  (ProEtaleWeilSheaf.constantTwist k ℓ (affineLine k) c).mapIso (P.kernelSheafObjIso ψ) ≪≫
    kernelObjConstantTwistIso P.π P.i' P.q ψ P.sheaf.obj c ≪≫
    kernelObjMapIso P.π P.i' P.q ψ e ≪≫
    (({ P with sheaf := E } : FourierPointDatum k ℓ).kernelSheafObjIso ψ).symm

/-- **The constant twist of a restricted kernel sheaf.** For a closed point datum `P`, a lisse
datum `D` with open `j : U ↪ 𝔸¹` and `c ∈ ℚ̄_ℓ^×`, `(j^* π_*(i'^* Lψ(xx') ⊗ q^* E))(c) ≅
j^* π_*(i'^* Lψ(xx') ⊗ q^* (E(c)))` as pro-étale Weil sheaves, the right side being the
restricted kernel sheaf of the datum `P` with its sheaf `E` replaced by the constant twist
`E(c)`. -/
noncomputable def constantTwistKernelSheafIso (D : WeilSheaf.LisseOnDenseOpen k ℓ)
    (P : FourierPointDatum k ℓ) (ψ : AddChar k (PadicAlgCl ℓ)) (c : (PadicAlgCl ℓ)ˣ) :
    (ProEtaleWeilSheaf.constantTwist k ℓ D.U c).obj
        ((WeilSheaf.upperStar D.j).obj (P.kernelSheaf ψ)).obj ≅
      ((WeilSheaf.upperStar D.j).obj
        (({ P with sheaf := P.sheaf.constantTwist c } : FourierPointDatum k ℓ).kernelSheaf ψ)).obj :=
  (ProEtaleWeilSheaf.constantTwist k ℓ D.U c).mapIso (upperStarObjIso D.j (P.kernelSheaf ψ)) ≪≫
    ((ProEtaleWeilSheaf.constantTwistCompUpperStarIso k ℓ D.j c).app (P.kernelSheaf ψ).obj).symm ≪≫
    (ProEtaleWeilSheaf.upperStar k ℓ D.j).mapIso
      (P.constantTwistKernelSheafObjIso ψ c _ (WeilSheaf.constantTwistObjIso P.sheaf c).symm) ≪≫
    (upperStarObjIso D.j _).symm

/-- The kernel sheaf of a closed point datum with finite reduced `Z` is lisse. -/
theorem FourierPointDatum.isLisse_kernelSheaf (P : FourierPointDatum k ℓ)
    [IsFinite (P.Z ↘ Spec (CommRingCat.of k))] [IsReduced P.Z] (ψ : AddChar k (PadicAlgCl ℓ)) :
    (P.kernelSheaf ψ).IsLisse := by
  have hL : ((WeilSheaf.upperStar P.i').obj (fourierKernel ψ)).IsLisse :=
    ProEtale.IsAdicLisseSheaf.upperStar _ (isLisse_fourierKernel ψ)
  have hE : ((WeilSheaf.upperStar P.q).obj P.sheaf).IsLisse :=
    ProEtale.IsAdicLisseSheaf.upperStar _ (WeilSheaf.isLisse_of_isFinite_of_isReduced _)
  unfold FourierPointDatum.kernelSheaf
  exact WeilSheaf.isLisse_lowerStar_of_isPullback (π := P.π) P.isPullback_projection
    (((WeilSheaf.upperStar P.i').obj (fourierKernel ψ)).tensorObj
      ((WeilSheaf.upperStar P.q).obj P.sheaf) hL) (hL.tensorObj hE)

/-- **Exceptional irreducible middle extensions map to a sheaf of kernel type.** For an
irreducible lisse datum `D` with a geometric constituent `Lψ(a x)|_Ū`, the geometric sheaf `F̄`
surjects onto `Lψ(a x)|_Ū` (`exists_epi_linearCharacter`), which maps nonzero into the restricted
kernel sheaf of the closed point datum `P` of `a` with `E = ℚ̄_ℓ`
(`exists_ne_zero_linearCharacter_kernelSheaf`). A Frobenius eigenvector of the composite gives a
nonzero Weil morphism `F ⟶ [ℚ̄_ℓ(b), j^* K_P] ≅ (j^* K_P)(b⁻¹) ≅ j^* K_{P(b⁻¹)}`
(`exists_ne_zero_ihomConstantTwist`, `constantTwistKernelSheafIso`), where `P(b⁻¹)` is `P` with
`E` replaced by `E(b⁻¹)`; its kernel sheaf is lisse, so the morphism extends to `j_* F`
(`exists_ne_zero_directImage_of_ne_zero`). -/
theorem exceptionalKernelMorphism : ExceptionalKernelMorphismStatement.{u} := by
  intro k _ _ ℓ _ _ ψ _ D a hD ha
  obtain ⟨p, hp⟩ := exists_epi_linearCharacter D hD ψ ha
  obtain ⟨P, hfin, hred, f, hf⟩ := exists_ne_zero_linearCharacter_kernelSheaf D ψ a
  have hφ : p ≫ f ≠ 0 := fun h ↦ hf (by rw [← cancel_epi p, h, comp_zero])
  obtain ⟨b, g, hg⟩ := exists_ne_zero_ihomConstantTwist D _ (p ≫ f) hφ
  let e := ihomConstantTwistIso b _ ≪≫ constantTwistKernelSheafIso D P ψ b⁻¹
  let g' : D.sheaf ⟶ (WeilSheaf.upperStar D.j).obj
      (({ P with sheaf := P.sheaf.constantTwist b⁻¹ } : FourierPointDatum k ℓ).kernelSheaf ψ) :=
    ObjectProperty.homMk (g ≫ e.hom)
  have hg' : g' ≠ 0 := fun h ↦ hg (by
    have h1 : g ≫ e.hom = 0 := congrArg (fun f ↦ f.hom) h
    rw [← cancel_mono e.hom, h1, zero_comp])
  have : IsFinite (({ P with sheaf := P.sheaf.constantTwist b⁻¹ } : FourierPointDatum k ℓ).Z ↘
    Spec (CommRingCat.of k)) := hfin
  have : IsReduced ({ P with sheaf := P.sheaf.constantTwist b⁻¹ } : FourierPointDatum k ℓ).Z :=
    hred
  obtain ⟨h, hh⟩ := exists_ne_zero_directImage_of_ne_zero D
    (FourierPointDatum.isLisse_kernelSheaf _ ψ) g' hg'
  exact ⟨{ P with sheaf := P.sheaf.constantTwist b⁻¹ }, h, hh⟩

end Langlands.Henniart.Laumon
