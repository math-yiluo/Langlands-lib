import Langlands.Correspondence.Laumon.SpecialCoverClosure
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import Langlands.CategoryTheory.Galois.RestrictionComparison

/-!
# Special covers through local monodromy

Katz's Main Theorem (1.4.1) (Katz 1986, p. 76; Laumon 1987, (2.2.2), p. 156, in the henselian
form) says that restriction to the punctured end `η_e` is an equivalence from the special covers
of `𝔾_m` relative to `e` onto all finite étale covers of `η_e`. In terms of the local monodromy
`ρ = gmLocalMonodromy k e : Gal(K^sep/K) → π₁(𝔾_m)` at the end field `K = endField k`, it
follows from two statements about finite quotients:

* (image) for every special cover `E`, every element of `π₁(𝔾_m)` acts on the fibre of `E` as
  some `ρ(σ)`;
* (kernel) for every finite étale cover `D` of `η_e` there is a special cover `E` such that
  every `σ` with `ρ(σ)` acting trivially on the fibre of `E` acts trivially on the fibre of
  `D`.

This module states the pair as `SpecialCoverMonodromyStatement` and proves
`SpecialCoverEquivalenceStatement` from it (`specialCoverEquivalence_of_monodromy`). It applies
the comparison criteria of `Langlands.CategoryTheory.Galois.RestrictionComparison` to base change
along `puncturedEndToGm k e`, with the closure properties of special covers from
`Langlands.Correspondence.Laumon.SpecialCoverClosure`. It uses that `Gal(K^sep/K)` is the
fundamental group of `η_e = Spec K` (`fieldGaloisToAut_isHomeomorph`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois

namespace AlgebraicGeometry.Scheme.FiniteEtale

/-- The identification of geometric fibres under base change, `F_s ∘ f^* ≅ F_{s ≫ f}`, is
equivariant along the induced map of fundamental groups `pullbackPathHom f s`. -/
theorem pullbackFiberIso_hom_app_smul {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (σ : Aut (fiber s)) (P : Y.FiniteEtale)
    (y : (fiber s).obj ((pullback f).obj P)) :
    (pullbackFiberIso f s).hom.app P (σ • y) =
      pullbackPathHom f s σ • (pullbackFiberIso f s).hom.app P y := by
  rw [mulAction_def, mulAction_def, pullbackPathHom_apply]
  change _ = (pullbackFiberIso f s).hom.app P (σ.asIso.hom.app ((pullback f).obj P)
    ((pullbackFiberIso f s).inv.app P ((pullbackFiberIso f s).hom.app P y)))
  have hy : (pullbackFiberIso f s).inv.app P ((pullbackFiberIso f s).hom.app P y) = y :=
    ConcreteCategory.congr_hom ((pullbackFiberIso f s).hom_inv_id_app P) y
  rw [hy]

end AlgebraicGeometry.Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

/-- The punctured end trait `η_e = Spec K` is connected, `K` being a field. -/
instance puncturedEnd_connectedSpace (k : Type u) [Field k] (e : FourierEnd) :
    ConnectedSpace (puncturedEnd k e) := inferInstance

/-- **Special covers through local monodromy** (Katz 1986, Main Theorem (1.4.1), p. 76, and its
proof, pp. 76–79; Laumon 1987, (2.2.2), p. 156). For a finite field `k` and an end `e`, write
`ρ = gmLocalMonodromy k e`, `F = fiber (gmEndPoint k e)` and `F'` for the fibre functor of
`η_e = Spec (endField k)` at `fieldGeometricPoint`. Then:

1. for every special cover `E` relative to `e` and every `g : Aut F` there is `σ` in the Galois
   group of the end field such that `g⁻¹ * ρ σ` acts trivially on `F.obj E`;
2. for every finite étale cover `D` of `η_e` there is a special cover `E` such that every `σ`
   for which `ρ σ` acts trivially on `F.obj E` acts trivially, through `fieldGaloisToAut`, on
   `F'.obj D`. -/
def SpecialCoverMonodromyStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (e : FourierEnd),
    (∀ E : (gmOpen k : Scheme.{u}).FiniteEtale, specialCover k e E →
      ∀ g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)),
        ∃ σ : Gal(endGenericClosure k/endField k),
          g⁻¹ * gmLocalMonodromy k e σ ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) E) ∧
    ∀ D : (puncturedEnd k e).FiniteEtale, ∃ E : (gmOpen k : Scheme.{u}).FiniteEtale,
      specialCover k e E ∧ ∀ σ : Gal(endGenericClosure k/endField k),
        gmLocalMonodromy k e σ ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) E →
          fieldGaloisToAut (endField k) (endGenericClosure k) σ ∈
            fiberKernel (Scheme.FiniteEtale.fiber
              (fieldGeometricPoint (endField k) (endGenericClosure k))) D

/-- **Katz's special-cover equivalence from local monodromy.** `SpecialCoverMonodromyStatement`
implies `SpecialCoverEquivalenceStatement`. -/
theorem specialCoverEquivalence_of_monodromy (H : SpecialCoverMonodromyStatement.{u}) :
    SpecialCoverEquivalenceStatement.{u} := by
  intro k _ _ e
  obtain ⟨ha, hb⟩ := H k e
  let x := fieldGeometricPoint (endField k) (endGenericClosure k)
  let f := puncturedEndToGm k e
  let τ := Scheme.FiniteEtale.pullbackFiberIso f x
  let h := Scheme.FiniteEtale.pullbackPathHom f x
  have hτ : ∀ (σ : Aut (Scheme.FiniteEtale.fiber x)) (X : (gmOpen k : Scheme.{u}).FiniteEtale)
      (y : (Scheme.FiniteEtale.fiber x).obj ((Scheme.FiniteEtale.pullback f).obj X)),
      τ.hom.app X (σ • y) = h σ • τ.hom.app X y :=
    fun σ X y => Scheme.FiniteEtale.pullbackFiberIso_hom_app_smul f x σ X y
  have hsurj := (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).bijective.2
  have ha' : ∀ E : (gmOpen k : Scheme.{u}).FiniteEtale, specialCover k e E →
      ∀ g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)),
        ∃ σ : Aut (Scheme.FiniteEtale.fiber x), g⁻¹ * h σ ∈
          fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) E := by
    intro E hE g
    obtain ⟨σ, hσ⟩ := ha E hE g
    exact ⟨fieldGaloisToAut (endField k) (endGenericClosure k) σ, hσ⟩
  have hb' : ∀ D : (puncturedEnd k e).FiniteEtale, ∃ E : (gmOpen k : Scheme.{u}).FiniteEtale,
      specialCover k e E ∧ ∀ σ : Aut (Scheme.FiniteEtale.fiber x),
        h σ ∈ fiberKernel (Scheme.FiniteEtale.fiber (gmEndPoint k e)) E →
          σ ∈ fiberKernel (Scheme.FiniteEtale.fiber x) D := by
    intro D
    obtain ⟨E, hE, hED⟩ := hb D
    refine ⟨E, hE, fun σ hσ => ?_⟩
    obtain ⟨σ₀, rfl⟩ := hsurj σ
    exact hED σ₀ hσ
  refine ⟨fun E E' hE hE' => ?_, fun D => ?_⟩
  · exact map_bijective_of_forall_exists_mem_fiberKernel (Scheme.FiniteEtale.pullback f) τ h hτ
      (specialCover k e) (fun _ _ h₁ h₂ => specialCover_coprod e h₁ h₂) ha' hE hE'
  · exact exists_iso_of_forall_exists_mem_fiberKernel (Scheme.FiniteEtale.pullback f) τ h hτ
      (specialCover k e) (specialCover_of_isTerminal e terminalIsTerminal)
      (fun _ _ h₁ h₂ => specialCover_prod e h₁ h₂) (specialCover_of_isInitial e initialIsInitial)
      (fun _ _ h₁ h₂ => specialCover_coprod e h₁ h₂) (fun f _ hY => specialCover_of_mono e f hY)
      (fun f _ hX => specialCover_of_epi e f hX) ha' hb' D

end Langlands.Henniart.Laumon
