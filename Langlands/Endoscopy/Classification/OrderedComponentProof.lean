import Langlands.Endoscopy.Classification.OrderedComponent

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open MeasureTheory QuotientIntegration PrincipalCuts _root_.Topology
universe g

private theorem quotient_transport {B D : Type g} [Group B] [Group D]
    [TopologicalSpace B] [TopologicalSpace D] [IsTopologicalGroup B] [IsTopologicalGroup D]
    [LocallyCompactSpace B] [LocallyCompactSpace D] [T2Space B] [T2Space D]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] (j : B →* D) (hj : IsOpenEmbedding j)
    {S : Subgroup B} {Z : Subgroup D} (hs : S = Z.comap j) (hz : IsClosed (Z : Set D))
    (hc : ∀ y : D, ∃ x : B, y * (j x)⁻¹ ∈ Z)
    {μ : Measure B} {ν : Measure D} [μ.IsHaarMeasure] [ν.IsHaarMeasure] (hjμ : ν.comap j = μ)
    (e : S →* Z) (he : ∀ x, (e x).val = j x.val)
    {ds : Measure S} [ds.IsHaarMeasure] [ds.IsMulRightInvariant]
    {dz : Measure Z} [dz.IsHaarMeasure] [dz.IsMulRightInvariant] (heμ : dz.comap e = ds)
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
    {a : Measure (LeftQuotient S)} {b : Measure (LeftQuotient Z)}
    (ha : IsCompatible S μ ds a) (hb : IsCompatible Z ν dz b) :
    ∃ E : LeftQuotient S ≃ᵐ LeftQuotient Z, MeasurePreserving E a b ∧
      ∀ x : B, E (Quotient.mk _ x) = Quotient.mk _ (j x) := by
  subst S
  have he' : e = j.subgroupComap Z := MonoidHom.ext fun x => Subtype.ext (he x)
  subst e
  let sc : SecondCountableTopology B := hj.isEmbedding.secondCountableTopology
  let E := leftQuotientHomeomorphOfOpenHom j (Z.comap j) Z rfl hj.continuous hj.isOpenMap hc
  refine ⟨E.toMeasurableEquiv, ⟨E.continuous.measurable, ?_⟩, fun x => rfl⟩
  exact IsCompatible.mapLeftQuotientMeasureOfOpenHom_eq j Z hj hc hz hjμ heμ ha hb

attribute [local instance high] LocalGroup.conjugation TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

private theorem measured_of_cover {L G : LocalGroup.{g}} (ι : G.X →* L.X)
    (hi : Function.Injective ι) (j : L.identity.toSubgroup →* G.X) (hj : IsOpenEmbedding j)
    (hij : ∀ x, ι (j x) = x.val) (hjμ : G.haar.comap j = Cut.measure L L.identity)
    (R : L.ConjugacyRow) (A : Fin R.count → Orbit G 1)
    (hR : CalibratedRow (L := L) (G := G) ι j R A)
    (hc : ∀ k, ∀ y : G.X, ∃ x, y * (j x)⁻¹ ∈ (TwistedSpace.ofAut (1 : MulAut G.X)).centralizer
      (A k).point) : ∃ M : Measured G ι R, M.orbit = A := by
  refine ⟨⟨A,?_⟩,rfl⟩
  intro k
  let := L.identity.isOpen.locallyCompactSpace
  let := (R.term k).space
  let := (R.term k).borel
  let := (A k).second
  obtain ⟨hx,e,he,ds,hds,hds',heμ,hd⟩ := hR k
  let T := TwistedSpace.ofAut (1 : MulAut G.X)
  have hs : MulAction.stabilizer L.identity.toSubgroup (R.term k).x =
      (T.centralizer (A k).point).comap j := by
    ext x
    change x.val * (R.term k).x * x.val⁻¹ = (R.term k).x ↔
      (j x)⁻¹ * (A k).point * j x = (A k).point
    rw [← hi.eq_iff (a := (j x)⁻¹ * (A k).point * j x) (b := (A k).point),
      map_mul, map_mul, map_inv, hij, hx, mul_inv_eq_iff_eq_mul, mul_assoc, inv_mul_eq_iff_eq_mul,
      eq_comm]
  obtain ⟨E,hE,hm⟩ := quotient_transport j hj hs (A k).measure.closed (hc k) hjμ e he heμ hd
    (A k).measure.compat
  refine ⟨E,hE,?_⟩
  intro q g hg
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  have hw := congrArg (T.orbitFunction (A k).point id) ((hm x).symm.trans hg)
  change T.conj (j x) (A k).point = T.conj g (A k).point at hw
  rw [← hw]
  change x.val⁻¹ * (R.term k).x * (x.val⁻¹)⁻¹ = ι ((j x)⁻¹ * (A k).point * j x)
  rw [map_mul, map_mul, map_inv, hij, hx, inv_inv]

private theorem covers {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {B D : Type g}
    [Group B] [Group D] (ι : D →* L.X) (j : B →* D)
    (hH : ∀ x, ι x ∈ H) (hι : ∀ x, ι x ∈ L.identity → ∃ u, j u = x)
    (a : D) (ha : H = L.identity ∨ (L.identity.toSubgroup.index = 2 ∧ ι a ∉ L.identity))
    (g : D) : ∃ u, g * (j u)⁻¹ ∈ (TwistedSpace.ofAut (1 : MulAut D)).centralizer a := by
  by_cases hg : ι g ∈ L.identity
  · obtain ⟨u,hu⟩ := hι g hg
    refine ⟨u,?_⟩
    rw [hu,mul_inv_cancel]
    exact Subgroup.one_mem _
  · rcases ha with h | ⟨hind,ho⟩
    · exact False.elim (hg (h ▸ hH g))
    have h : ι (a⁻¹ * g) ∈ L.identity.toSubgroup := by
      rw [map_mul, map_inv, Subgroup.mul_mem_iff_of_index_two hind, Subgroup.inv_mem_iff]
      exact iff_of_false ho hg
    obtain ⟨u,hu⟩ := hι _ h
    refine ⟨u,?_⟩
    rw [hu,mul_inv_rev,inv_inv, ← mul_assoc,mul_inv_cancel,one_mul]
    change a⁻¹ * a * a = a
    rw [inv_mul_cancel,one_mul]

theorem orderedComponent : OrderedComponentStatement.{g} := by
  constructor
  · intro L H h R A ho hR
    have hj : IsOpenEmbedding (Subgroup.inclusion h) :=
      IsOpenEmbedding.of_comp _ H.isOpen.isOpenEmbedding_subtypeVal
        L.identity.isOpen.isOpenEmbedding_subtypeVal
    have hjμ : (Cut.measure L H).comap (Subgroup.inclusion h) =
        Cut.measure L L.identity := by
      have hi : MeasurableEmbedding H.toSubgroup.subtype :=
        H.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
      unfold Cut.measure
      rw [Measure.comap_comap (fun _ hs => hj.measurableEmbedding.measurableSet_image.mpr hs)
        hi.injective (fun _ hs => hi.measurableSet_image.mpr hs)]
      rfl
    refine measured_of_cover (G := L.acted H) H.toSubgroup.subtype Subtype.val_injective
      (Subgroup.inclusion h) hj (fun _ => rfl) hjμ R A hR ?_
    intro k
    exact covers H.toSubgroup.subtype (Subgroup.inclusion h) (fun x => x.property)
      (fun x hx => ⟨⟨x.val,hx⟩,rfl⟩) (A k).point
      (ho.imp_right fun hh => ⟨hh.1,hh.2 k⟩)
  · intro L H C R A ho hR
    refine measured_of_cover (L := C.leviGroup) (G := C.leviGroup)
      (MonoidHom.id C.M) Function.injective_id C.leviGroup.identity.toSubgroup.subtype
      C.leviGroup.identity.isOpen.isOpenEmbedding_subtypeVal (fun _ => rfl) rfl R A hR ?_
    intro k
    exact covers (L := L) (H := H) (H.toSubgroup.subtype.comp C.M.subtype)
      C.leviGroup.identity.toSubgroup.subtype (fun x => x.val.property)
      (fun x hx => ⟨⟨x,hx⟩,rfl⟩) (A k).point
      (ho.imp_right fun hh => ⟨hh.1,hh.2 k⟩)

end Langlands.Endoscopy.Classification.LocalGroup
