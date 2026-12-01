import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CurveBoundaryLisse
import WeilConjectures.WeilSheaf.SupportSubobject
import WeilConjectures.WeilSheaf.UpperStarExact
import WeilConjectures.WeilSheaf.LisseFiltration

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.WeilSheaf

section Stalks

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (.of k₀))] [LocallyOfFiniteType (X ↘ Spec (.of k₀))]

/-- A subsheaf has geometric stalks of dimension at most those of the ambient sheaf: the stalk
maps of a monomorphism are injective (`AlgebraicGeometry.WeilSheaf.injective_stalkAtMap`). -/
theorem finrank_stalk_le_of_mono {A B : WeilSheaf k₀ l X} (f : A ⟶ B) [Mono f]
    (x : X.finitePoints) :
    Module.finrank (PadicAlgCl l) (A.stalk x).carrier ≤
      Module.finrank (PadicAlgCl l) (B.stalk x).carrier :=
  LinearMap.finrank_le_finrank_of_injective (injective_stalkAtMap _ _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
      (X ↘ Spec (CommRingCat.of k₀)) x) f)

set_option backward.isDefEq.respectTransparency false in
/-- A monomorphism of Weil sheaves whose source and target have geometric stalks of the same
dimension at every closed point is an isomorphism. Its stalk maps are injective, hence bijective,
so the stalks of its cokernel, onto which those of the target map with the stalk maps of the
monomorphism composing to zero, vanish; a Weil sheaf whose stalks at the closed points vanish is
zero (`AlgebraicGeometry.WeilSheaf.isZero_of_support_eq_empty`). -/
theorem isIso_of_mono_of_finrank_stalk_eq {A B : WeilSheaf k₀ l X} (f : A ⟶ B) [Mono f]
    (h : ∀ x : X.finitePoints, Module.finrank (PadicAlgCl l) (A.stalk x).carrier =
      Module.finrank (PadicAlgCl l) (B.stalk x).carrier) : IsIso f := by
  have hQ : IsZero (cokernel f) := by
    refine isZero_of_support_eq_empty (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_)
    have hs := Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
      (X ↘ Spec (CommRingCat.of k₀)) x
    have hsurj : Function.Surjective (stalkAtMap _ _ hs f) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h x)).1
        (injective_stalkAtMap _ _ hs f)
    have : Nontrivial ((cokernel f).stalkAt _ _ hs).carrier := hx
    obtain ⟨q, hq⟩ := exists_ne (0 : ((cokernel f).stalkAt _ _ hs).carrier)
    obtain ⟨b, rfl⟩ := surjective_stalkAtMap _ _ hs (cokernel.π f) q
    obtain ⟨a, rfl⟩ := hsurj b
    rw [← stalkAtMap_comp, cokernel.condition, stalkAtMap_zero] at hq
    exact hq rfl
  have : Epi f := Preadditive.epi_of_isZero_cokernel f hQ
  exact isIso_of_mono_of_epi f

end Stalks

section Unit

/-- For an adjunction `F ⊣ G`, the unit `adj.unit.app X : X ⟶ G (F X)` becomes a split
monomorphism after applying `F`, with retraction the counit at `F X` (the triangle identity). -/
theorem isSplitMono_map_unit_app {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) (X : 𝒞) :
    IsSplitMono (F.map (adj.unit.app X)) :=
  ⟨⟨⟨adj.counit.app (F.obj X), adj.left_triangle_components X⟩⟩⟩

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {C U : Scheme.{u}} [C.Over (Spec (.of k₀))] [U.Over (Spec (.of k₀))]
  [LocallyOfFiniteType (C ↘ Spec (.of k₀))]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k₀))]

omit [QuasiCompact j] in
/-- **A sheaf without punctual subsheaves injects along a restriction monomorphism.** Let
`j : U ⟶ C` be an open immersion missing only finitely many closed points of `C`, and `H` a Weil
sheaf on `C` all of whose subsheaves with finite support vanish. A morphism `η : H ⟶ E` whose
restriction `j^* η` is a monomorphism is a monomorphism: its kernel `N` restricts to zero on `U`,
`j^*` preserving kernels, so the support of `N` lies in the finite set of closed points outside
`U`, and `N` vanishes. -/
theorem mono_of_mono_upperStar_map {H E : WeilSheaf k₀ l C} (η : H ⟶ E)
    [Mono ((upperStar j).map η)]
    (hH : ∀ (G : WeilSheaf k₀ l C) (ι : G ⟶ H), Mono ι → G.support.Finite → IsZero G)
    (hfin : {y : C.finitePoints | y.1 ∉ Set.range j.base}.Finite) : Mono η := by
  have : LocallyOfFiniteType (U ↘ Spec (.of k₀)) := comp_over j (Spec (.of k₀)) ▸ inferInstance
  have hκ : (upperStar j).map (kernel.ι η) = 0 := by
    rw [← cancel_mono ((upperStar j).map η), ← Functor.map_comp, kernel.condition,
      Functor.map_zero, zero_comp]
  have hz : IsZero ((upperStar j).obj (kernel η)) := IsZero.of_mono_eq_zero _ hκ
  have hsupp : (kernel η).support ⊆ {y | y.1 ∉ Set.range j.base} := by
    rintro y hy ⟨u, hu⟩
    let u' : U.finitePoints := ⟨u, (j.mem_finitePoints_iff_of_isIso u).1 (hu ▸ y.2)⟩
    have h₁ := finrank_stalk_upperStar j (kernel η) u' y hu
    have : Subsingleton (((upperStar j).obj (kernel η)).stalk u').carrier :=
      subsingleton_stalk_of_isZero hz u'
    rw [Module.finrank_zero_of_subsingleton] at h₁
    have : Nontrivial ((kernel η).stalk y).carrier := hy
    exact (Module.finrank_pos (R := PadicAlgCl l)
      (M := ((kernel η).stalk y).carrier)).ne' h₁.symm
  exact Preadditive.mono_of_isZero_kernel η
    (hH (kernel η) (kernel.ι η) inferInstance (hfin.subset hsupp))

/-- **A sheaf without punctual subsheaves injects into `j_* j^*`.** Let `j : U ⟶ C` be a
quasi-compact open immersion missing only finitely many closed points of `C`, and `H` a Weil
sheaf on `C` all of whose subsheaves with finite support vanish. Then the unit
`H ⟶ j_* j^* H` of the adjunction `j^* ⊣ j_*`
(`AlgebraicGeometry.WeilSheaf.upperStarLowerStarAdjunction`) is a monomorphism: its restriction
to `U` is a split monomorphism, with retraction the counit, by the triangle identity
(`Langlands.Henniart.Laumon.isSplitMono_map_unit_app`), so
`Langlands.Henniart.Laumon.mono_of_mono_upperStar_map` applies. -/
theorem mono_upperStarLowerStarAdjunction_unit_app {H : WeilSheaf k₀ l C}
    (hH : ∀ (G : WeilSheaf k₀ l C) (ι : G ⟶ H), Mono ι → G.support.Finite → IsZero G)
    (hfin : {y : C.finitePoints | y.1 ∉ Set.range j.base}.Finite) :
    Mono ((upperStarLowerStarAdjunction (k₀ := k₀) (l := l) j).unit.app H) := by
  have := isSplitMono_map_unit_app (upperStarLowerStarAdjunction (k₀ := k₀) (l := l) j) H
  exact mono_of_mono_upperStar_map j _ hH hfin

/-- Existential form of `Langlands.Henniart.Laumon.mono_upperStarLowerStarAdjunction_unit_app`:
under the same hypotheses, `H` admits a monomorphism into `j_* j^* H`, namely the adjunction
unit. -/
theorem exists_mono_directImage_upperStar {H : WeilSheaf k₀ l C}
    (hH : ∀ (G : WeilSheaf k₀ l C) (ι : G ⟶ H), Mono ι → G.support.Finite → IsZero G)
    (hfin : {y : C.finitePoints | y.1 ∉ Set.range j.base}.Finite) :
    ∃ η : H ⟶ (directImage j).obj ((upperStar j).obj H), Mono η :=
  ⟨_, mono_upperStarLowerStarAdjunction_unit_app j hH hfin⟩

end Unit

section Specialization

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {C U : Scheme.{u}} [C.Over (Spec (.of k₀))] [U.Over (Spec (.of k₀))] [IsIntegral C]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k₀))] [LocallyOfFiniteType (C ↘ Spec (.of k₀))]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U] [j.IsOver (Spec (.of k₀))]

set_option backward.isDefEq.respectTransparency false in
/-- **Specialization of a sheaf embedded in the direct image of its restriction.** Let `C` be a
smooth integral curve over a finite field `k₀`, `j : U ⟶ C` a nonempty quasi-compact open, and
`H` a Weil sheaf on `C`, lisse on `U`, with a monomorphism `η : H ⟶ j_* j^* H`. Then every closed
point `z` of `C` has a closed point `y` of `U` such that the geometric stalk of `H` at `z` has
dimension at most that of `j^* H` at `y`, and if the two dimensions agree, then `H` is lisse on an
open of `C` containing `z`.

At a point of `U` take `y = z`. Outside `U`, the stalk of `H` at `z` embeds in that of `j_* j^* H`,
whose dimension is bounded by that of `j^* H` at some `y`, with equality only when `j_* j^* H` is
lisse on an open `W ∋ z` consisting of points of `U` and `z`
(`Langlands.Henniart.Laumon.exists_finrank_stalk_directImage_le_of_isLisse`). If the
dimensions of the stalks of `H` at `z` and of `j^* H` at `y` agree, the restriction of `η` to `W`
is a monomorphism whose source and target have stalks of the same dimension at every closed point
of `W`: at `z` by the above, at points of `U` because `η` restricts to an isomorphism on `U` on
stalks, both stalks being that of `j^* H`. It is therefore an isomorphism
(`Langlands.Henniart.Laumon.isIso_of_mono_of_finrank_stalk_eq`), and the restriction of `H` to
`W` is lisse. -/
theorem exists_finrank_stalk_le_of_mono_directImage {H : WeilSheaf k₀ l C}
    (η : H ⟶ (directImage j).obj ((upperStar j).obj H)) [Mono η]
    (hL : ((upperStar j).obj H).IsLisse) (z : C.finitePoints) :
    ∃ y : U.finitePoints,
      Module.finrank (PadicAlgCl l) (H.stalk z).carrier ≤
          Module.finrank (PadicAlgCl l) (((upperStar j).obj H).stalk y).carrier ∧
        (Module.finrank (PadicAlgCl l) (H.stalk z).carrier =
            Module.finrank (PadicAlgCl l) (((upperStar j).obj H).stalk y).carrier →
          ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k₀))) (ι : W ⟶ C) (_ : IsOpenImmersion ι)
            (_ : ι.IsOver (Spec (.of k₀))), z.1 ∈ Set.range ι.base ∧
            ((upperStar ι).obj H).IsLisse) := by
  have : LocallyOfFiniteType (U ↘ Spec (.of k₀)) := comp_over j (Spec (.of k₀)) ▸ inferInstance
  by_cases hz : z.1 ∈ Set.range j.base
  · obtain ⟨u, hu⟩ := hz
    let u' : U.finitePoints := ⟨u, (j.mem_finitePoints_iff_of_isIso u).1 (hu ▸ z.2)⟩
    have h₁ := finrank_stalk_upperStar j H u' z hu
    exact ⟨u', h₁.ge, fun _ ↦ ⟨U, _, j, inferInstance, _, ⟨u, hu⟩, hL⟩⟩
  obtain ⟨y, hle, hW⟩ := exists_finrank_stalk_directImage_le_of_isLisse j hL z hz
  have hm := finrank_stalk_le_of_mono η z
  refine ⟨y, hm.trans hle, fun heq ↦ ?_⟩
  have hz' : Module.finrank (PadicAlgCl l) (H.stalk z).carrier =
      Module.finrank (PadicAlgCl l) (((directImage j).obj ((upperStar j).obj H)).stalk z).carrier :=
    le_antisymm hm (hle.trans heq.ge)
  obtain ⟨W, _, ι, _, _, hzW, hWU, hLW⟩ := hW (hz'.symm.trans heq)
  have hWfin : LocallyOfFiniteType (W ↘ Spec (.of k₀)) :=
    comp_over ι (Spec (.of k₀)) ▸ inferInstance
  have hiso : IsIso ((upperStar ι).map η) := by
    refine isIso_of_mono_of_finrank_stalk_eq _ fun w ↦ ?_
    let c : C.finitePoints := ⟨ι.base w.1, (ι.mem_finitePoints_iff_of_isIso w.1).2 w.2⟩
    rw [finrank_stalk_upperStar ι H w c rfl,
      finrank_stalk_upperStar ι ((directImage j).obj ((upperStar j).obj H)) w c rfl]
    rcases hWU w.1 with ⟨u, hu⟩ | hw
    · let u' : U.finitePoints := ⟨u, (j.mem_finitePoints_iff_of_isIso u).1 (hu ▸ c.2)⟩
      obtain ⟨e⟩ := nonempty_equiv_stalk_directImage j ((upperStar j).obj H) u' c hu
      rw [← finrank_stalk_upperStar j H u' c hu]
      exact e.toLinearEquiv.finrank_eq.symm
    · have hc : c = z := Subtype.ext hw
      rw [hc]
      exact hz'
  exact ⟨W, _, ι, inferInstance, _, hzW, hLW.of_iso (asIso ((upperStar ι).map η)).symm⟩

end Specialization

end Langlands.Henniart.Laumon
