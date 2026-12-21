import Langlands.Endoscopy.CoTempered.MarkedMixed
import Langlands.Endoscopy.CoTempered.SelectedApplicationProof
import Langlands.Endoscopy.CoTempered.SelectedStandardProof
import Langlands.Endoscopy.CoTempered.StarScalarProof
import Langlands.Endoscopy.CoTempered.PairedExtensionProof
import Langlands.Endoscopy.CoTempered.PairedDescentProof

/-! # Mixed specialization on the selected standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification GenericIntertwining PairedExtension
open Langlands.Endoscopy.LocalFactor
open scoped Classical

universe u g r i o t v k a l j m n

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000

/-- Extract one bottom map and one extension value, with the comparison
on the given diagram and its image. -/
theorem MixedFamily.specialize (mix : MixedSpecializationStatement.{u,g,r,m,n})
    (product : NormalizedProductOnStatement.{g,r})
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    {K : OpenSubgroup G} {D : WeylDiagram.{g,r} K} {w : G} {X : StarFactors.{u}}
    (inputs : MixedFamily.{u,g,r,m,n} D w X) (dual : X.ResidualDual) :
    Function.Injective (D.maximal 0) ∧ ∃ B : ∀ s, (D.compact.fiber s).Bottom,
      let F := D.compact.fiber 0
      ∀ e : F.Identification, e.Natural → (∃ f, F.left.vertical (e.top f) ≠ 0) →
        ∃ c, ExtendsAtZero X.ratio c ∧ c ≠ 0 ∧ D.compact.charts.OnImage B c ∧
          (∀ f, e.paired (F.left.vertical f) = c • F.left.vertical (e.top f)) ∧
          ∀ f, F.right.vertical (F.sorted f) = c⁻¹ • F.maximal (F.left.vertical f) := by
  obtain ⟨k, e, Y, H, J, g₀, rfl, hg, nz, prod, P, L, N, O, R, _, _, _, _, _, _,
    μN, _, μ, d, T, I, hw, hr, same, closed, values, reg, inj, U, op, ne, line⟩ := inputs
  refine ⟨inj, J.bottom, ?_⟩
  intro F ι natural test
  obtain ⟨⟨c', hc', _, eq⟩, c, hc, unit, img, inv⟩ :=
    mix product H J g₀ hg nz prod R μN X μ T I dual (hw.trans hr) same closed values reg inj
      U op ne line ι natural test
  have : c' = c := hc'.unique hc
  subst c'
  exact ⟨c, hc, unit, img, eq, inv⟩

private theorem even_surjective {X : StarData.{u,g,r,i,o}} (A : SortedModel X)
    (onto : Function.Surjective A.ι) : Function.Surjective A.into := by
  have inv : A.ι.toLinearMap.comp A.pr.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact congrArg A.ι (A.split x)
  intro f
  refine ⟨A.out f, ?_⟩
  change A.residualMap A.ι (A.standard (A.standard.symm (A.residualMap A.pr f))) = f
  rw [Representation.Equiv.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let z : TensorProduct ℂ A.U A.Y := f.1.1 x
  change TensorProduct.map LinearMap.id A.ι.toLinearMap
    (TensorProduct.map LinearMap.id A.pr.toLinearMap z) = z
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, inv, LinearMap.id_comp, TensorProduct.map_id]
  rfl

private theorem marked_test {X : StarData.{u,g,r,i,o}} (M : StarMaps X)
    (spec : M.Specialization) : ∃ f, M.vertical (M.top f) ≠ 0 := by
  have hi : X.π.IsIrreducible :=
    (X.ambient.packet.label X.ambient.occ).val.exists_eq.choose_spec.choose
  have := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hi
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ X.G) X.π.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : X.π.representation.asModule)
  have hn : X.incl v ≠ 0 := fun h => hv (X.injective (h.trans (map_zero X.incl).symm))
  obtain ⟨f, hf⟩ := spec.1.symm ▸ (Set.mem_range_self v : X.incl v ∈ Set.range X.incl)
  change M.vertical (M.into f) = X.incl v at hf
  refine ⟨M.into f, ?_⟩
  rw [spec.2, map_smul, hf]
  apply smul_ne_zero _ hn
  split
  · exact one_ne_zero
  · exact (AddChar.val_isUnit _ _).ne_zero

/-- Identify the marked occurrence using the same reordering integral
that gives naturality, then specialize in the compact picture. -/
theorem markedMixed : MarkedMixedStatement.{u,g,r,i,o,t,v,k,a,l,j,m,n} := by
  intro mix product V _ _ L G ψ packet p X _ _ K paired Y ψ₁ Λ S ρ H middle Q C E dual inputs
    trivial even odd opposite jacquet P w _ _ J M src closed flags factors hy block weight_ne
    reflection T _ _ q₀ slices
  have order : E.maps.Reordering E.column Q opposite := by
    let := J.left.measure_finite
    let := J.left.measure_positive
    refine C.compact_reordering E.F E.fine E.image E.decomp paired J.left.measure J.left.weyl
      M.target closed flags J.left.realizes J.nonzero ?_
    intro f
    rw [← src]
    exact M.left f
  obtain ⟨head, nz, mult, compl, same⟩ :=
    selectedApplication X E.maps E.column Q opposite jacquet order factors
  have spec : E.maps.Specialization := selectedStandard X E.maps E.column rfl head nz mult compl same
    (E.decomp.stages E.column paired trivial) rfl even odd
  have form : Formulas (L.transfer G.extension) p.residual X.ambient.group
      (L.transfer Y.extension) (Y.key ψ₁) := by
    have he : X.ambient.group = (L.table G.extension).group (G.key ψ) :=
      congrArg StarMember.group K.ambient
    rw [he]
    exact pairedExtension L G ψ packet p K.j K.one Y hy ψ₁ block
  obtain ⟨inj, B, compare⟩ := inputs.specialize mix product dual
  have hi := E.F.injective E.maximal E.maxZero inj
  let models := E.F.pairedModels E.maximal E.translated E.maxZero slices
  obtain ⟨natural, _, hp⟩ := pairedDescent (L.transfer G.extension) p.residual X.ambient.group
    (L.transfer Y.extension) (Y.key ψ₁) form K.inducingOcc weight_ne E.M E.S reflection hi
    E.identification q₀ models J.family J.left.measure (fun _ => J.scalar) closed J.converges
    J.regular ⟨M⟩
  have pair : ∀ f, E.image (E.maps.paired f) = E.identification.paired (E.image f) :=
    fun f => E.maximal.source.injective ((E.paired_eq f).trans (hp _).symm)
  obtain ⟨f, hf⟩ := marked_test E.maps spec
  have test : (E.F.left.column 0).vertical (E.identification.top (E.source f)) ≠ 0 := by
    rw [← E.top, ← E.vertical]
    exact fun h => hf (E.image.injective (h.trans (map_zero E.image).symm))
  obtain ⟨c, hc, unit, img, path, inv⟩ := compare E.identification natural ⟨_, test⟩
  have full : ∀ x, E.maps.paired (E.maps.vertical x) = c • E.maps.vertical (E.maps.top x) := by
    intro x
    apply E.image.injective
    change E.image (E.maps.paired (E.maps.vertical x)) = E.image (c • E.maps.vertical (E.maps.top x))
    rw [pair, map_smul, E.vertical, E.vertical, E.top]
    exact path (E.source x)
  refine ⟨spec, starScalar E.maps spec c hc full, fun eq => ⟨spec, eq, c, hc, full⟩,
    B, ⟨c, hc, unit, full⟩, natural, c, hc, unit, img, full, inv, fun x => ?_, fun hb x => ?_⟩
  · rw [full, spec.2, map_smul]
  · have onto : Function.Surjective E.maps.into := even_surjective middle.model (middle.even hb)
    obtain ⟨y, rfl⟩ := onto x
    have top : E.maps.top (E.maps.into y) = E.maps.into y := by
      rw [spec.2, ite_eq_left hb, one_smul]
    exact ⟨top, by rw [full, top]⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
