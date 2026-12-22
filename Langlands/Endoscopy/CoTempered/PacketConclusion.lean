import Langlands.Endoscopy.CoTempered.PacketMarked

/-! # Specialization with the prescribed dotted operator at the marked packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
open Langlands.Endoscopy.Classification Parameter GenericIntertwining PairedExtension
open Langlands.Endoscopy.LocalFactor Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l z j w m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 100000

private theorem vertical_test {X : StarData.{u,g,r,i,o}} {M : StarMaps X}
    (spec : M.Specialization) : ∃ f, M.vertical (M.top f) ≠ 0 := by
  by_contra! h
  have hi : X.π.IsIrreducible :=
    (X.ambient.packet.label X.ambient.occ).val.exists_eq.choose_spec.choose
  have := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hi
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ X.G) X.π.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : X.π.representation.asModule)
  have hmem : X.incl v ∈ Set.range X.incl := Set.mem_range_self v
  rw [← spec.1] at hmem
  obtain ⟨f, hf⟩ := hmem
  change M.vertical (M.into f) = X.incl v at hf
  have he := h (M.into f)
  rw [spec.2, map_smul, hf] at he
  apply hv
  apply X.injective
  refine Eq.trans ?_ (map_zero X.incl).symm
  exact (smul_eq_zero.mp he).resolve_left (by
    split
    · exact one_ne_zero
    · exact (AddChar.val_isUnit _ _).ne_zero)

variable {V : Type t} [Group V] [TopologicalSpace V]
  {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
  {X : StarData.{u,g,max g r,i,o}}
  {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
  [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
  {T : StarKeyData X (L.table G.extension) p} {N : p.Counts} {y : N.Occ}
  {M : StarMarked (L.ops G.extension) S T N y} {paired : X.I.act.IntertwiningMap X.I.act}

namespace PacketCompact
variable {Y : Index (Quadratic V)} {ψ₁ : Y.Param} {A : SortedModel X} {Q : Parabolic X.G}
  {C : A.Refined Q} {Z : PacketCompact.{u,g,r,i,o,t,v,k,a,j} L T Y ψ₁ C}
  {W : Type w} [Group W] (H : AnalyticData.{u,g,r,i,o,t,v,k,a,j,w,m,n} Z W)

include H in
/-- Keep the bottom arrow of the given rational presentation when
specializing, using the selected image for the nonvanishing test. -/
theorem AnalyticData.onImage (b : Binary (T := T) paired Z.M)
    (inj : Function.Injective (Z.F 0)) (dual : X.factors.ResidualDual)
    (spec : (Z.refined b).maps.Specialization) (natural : (Z.refined b).identification.Natural)
    {c : ℂ} (hc : ExtendsAtZero X.factors.ratio c) :
    Z.images.diagram.compact.charts.OnImage Z.images.bottom c := by
  let E := Z.refined b
  obtain ⟨f, hf⟩ := vertical_test spec
  have test : (E.F.left.column 0).vertical (E.identification.top (E.source f)) ≠ 0 := by
    rw [← E.top, ← E.vertical]
    exact fun eq => hf (E.image.injective (eq.trans (map_zero E.image).symm))
  let := H.meas
  let := H.borel
  let := H.meas₁
  let := H.borel₁
  let := H.meas₀
  let := H.borel₀
  let := H.haar
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp H.integrals
  obtain ⟨_, d, hd, _, img, _⟩ := mixedSpecialization normalizedProductOn H.matrix.presentation
    Z.images H.exceptional H.entire H.nonzero (H.matrix.products H.weyl) H.R H.μN X.factors
    H.μ H.τ H.inv dual (Z.representative.trans H.lift) H.levi H.closed H.clear H.regular inj
    U ho ⟨H.point, hp⟩ (fun s hs ha hb => by
      obtain ⟨D, hD⟩ := hU hs ha hb
      exact ⟨D, (D.realizes_iff_flat _ _ _ _ ha hb).mpr hD⟩) E.identification natural ⟨_, test⟩
  exact (hc.unique hd).symm ▸ img

end PacketCompact

namespace MarkedInput
variable (A : MarkedInput.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} M paired)

/-- The selected standard module, its scalar test, and the full diagram
with the dotted operator of the prescribed upper series. -/
structure Diagram where
  binary : Binary (T := T) paired A.Z.M
  selected : (A.Z.refined binary).maps.Specialization
  criterion : (A.Z.refined binary).maps.Acts ↔ X.Equation
  test : X.Equation → StarTest (A.Z.refined binary).maps
  conclusion : ClassicalConclusion (A.Z.refined binary).maps A.Z.images.diagram.compact.charts
    A.Z.images.bottom (A.Z.refined binary).identification

theorem diagramOfInjective (packet : L.PacketInput G)
    (op : HEq paired ((L.ops G.extension).blockOp p T.one T.j p.flipAll
      (((L.table G.extension).packet p.residual).toSupport y.1)).selfMap)
    (free : ((L.table G.extension).packet p.residual).MultiplicityFree)
    (inj : Function.Injective (A.Z.F 0)) : Nonempty A.Diagram := by
  let := A.group
  let := A.meas
  let := A.borel
  let b := (A.Z.atMark M op starBlockModel).some
  let E := A.Z.refined b
  have hs := completeReducibility X.factors.F X.factors.E X.factors.n
  have dual := residualDuality T (hs.2 _) (hs.1 _) M.ordinary.key M.ordinary.coord M.ordinary.φ
    M.ordinary.parameter _ M.ordinary.decomposes
  have hw : weight (L.table G.extension) p.residual (inducingClass L T) ≠ 0 := by
    unfold weight
    rw [Finset.sum_eq_single T.inducingOcc, ite_eq_left rfl]
    · exact (AddChar.val_isUnit _ _).ne_zero
    · intro c _ h
      exact ite_eq_right (fun eq => h (free (congrArg Subtype.val eq)))
    · simp
  have trivial : ∀ h ∈ E.decomp.pieces, h.op.selfMap = 1 :=
    fun h mem => (A.models h mem).selfMap UntwistedGL.identity.{u,z}.1
  obtain ⟨spec, criterion, test, _, comm, natural, c, hc, unit, _, full, inv, summand, even⟩ :=
    markedMixed mixedSpecialization normalizedProductOn L G ψ packet p T paired A.Y A.ψ₁
      A.middle E dual (A.analytic.mixedFamily inj) trivial A.even A.odd A.opposite (A.jacquet b)
      A.J (A.checks b).models (A.checks b).source A.closed A.flags A.factors A.hy A.block
      hw A.reflection A.Z.q₀ (A.Z.slices b)
  have img := A.analytic.onImage b inj dual spec natural hc
  exact ⟨b, spec, criterion, test, comm, natural, c, hc, unit, img, full, inv, summand, even⟩

end MarkedInput
end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
