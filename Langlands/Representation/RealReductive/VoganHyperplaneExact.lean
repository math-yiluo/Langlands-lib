import Langlands.Representation.RealReductive.VoganHyperplaneAdjoint
import Langlands.Representation.RealReductive.VoganStandardComposite
import Langlands.Representation.KFiniteDual

/-! # Exact sequence coinduction and the derived composite -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.Hyperplane
open ModuleRep ModuleCochainComplex
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M}
  {i : P.RelativePairHom Q} {D : WeightDenominator Q} (h : Hyperplane i D)
  [FiniteDimensional ℂ M] (I : ModuleCochainComplex.{u,v,w} P)

/-- Apply the sequence model to every term and map. -/
def coinducedComplex : ModuleCochainComplex.{u,v,w} Q where
  term n := h.coinduced (I.term n)
  d n := mapSeq D (V := I.term n) (W := I.term (n+1)) (I.d_intertwines n).1
  d_intertwines n := h.mapSeq_intertwines (I.d_intertwines n)
  d_comp_d n := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext m
    exact DFunLike.congr_fun (I.d_comp_d n) (x.val m)

theorem isRightAdjointComplex : I.IsRightAdjointComplex i (h.coinducedComplex I) :=
  ⟨fun n => h.counit (I.term n),fun n => h.isRightAdjointValue (I.term n),fun _ => rfl⟩

variable [IsTopologicalGroup K] [CompactSpace K]

private theorem partial_inverse {V W : ModuleRep.{u,v,w} P}
    {p : V.Space →ₗ[ℂ] W.Space} (hp : V.Intertwines W p) :
    ∃ s : W.Space →ₗ[ℂ] V.Space, (∀ k x, s (W.groupAction k x) = V.groupAction k (s x)) ∧
      ∀ x, p (s (p x)) = p x := by
  let t := p.intertwiningMap_of_isIntertwiningMap V.groupAction W.groupAction hp.1
  let q := Representation.IntertwiningMap.equivLinearMapAsModule _ _ t
  let : IsSemisimpleModule (_root_.MonoidAlgebra ℂ K) V.groupAction.asModule :=
    Langlands.KFiniteDual.isSemisimpleModule V.isGKModule.1 V.isGKModule.2.1
  let : IsSemisimpleModule (_root_.MonoidAlgebra ℂ K) W.groupAction.asModule :=
    Langlands.KFiniteDual.isSemisimpleModule W.isGKModule.1 W.isGKModule.2.1
  obtain ⟨a,ha⟩ := IsSemisimpleModule.lifting_property q.rangeRestrict
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩) LinearMap.id
  obtain ⟨b,hb⟩ := IsSemisimpleModule.extension_property q.range.subtype
    q.range.subtype_injective a
  let s := (Representation.IntertwiningMap.equivLinearMapAsModule W.groupAction V.groupAction).symm b
  refine ⟨s.toLinearMap,fun k x => LinearMap.congr_fun (s.isIntertwining' k) x,?_⟩
  intro x
  change q (b (q.range.subtype (q.rangeRestrict x))) = q x
  have eb := DFunLike.congr_fun hb (q.rangeRestrict x)
  rw [LinearMap.comp_apply] at eb
  rw [eb]
  exact congrArg Subtype.val (DFunLike.congr_fun ha (q.rangeRestrict x))

theorem exact (n : ℕ) (he : LinearMap.range (I.d n) = LinearMap.ker (I.d (n+1))) :
    LinearMap.range ((h.coinducedComplex I).d n) = LinearMap.ker ((h.coinducedComplex I).d (n+1)) := by
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr ((h.coinducedComplex I).d_comp_d n)) ?_
  intro y hy
  obtain ⟨s,hk,hs⟩ := partial_inverse (I.d_intertwines n)
  let y' : space D (I.term (n+1)) := y
  refine ⟨mapSeq D (V := I.term (n+1)) (W := I.term n) hk y',?_⟩
  apply Subtype.ext
  funext m
  have hm : y'.val m ∈ LinearMap.range (I.d n) := by
    rw [he,LinearMap.mem_ker]
    have hy' : (h.coinducedComplex I).d (n+1) y = 0 := hy
    exact congrArg (fun z : space D (I.term (n+2)) => z.val m) hy'
  change I.d n (s (y'.val m)) = y'.val m
  obtain ⟨x,hx⟩ := hm
  rw [← hx,hs]

variable {K' : Type u} [Group K'] [TopologicalSpace K']
  {M' : Type v} [LieRing M'] [LieAlgebra ℂ M'] {R : HarishChandraPair K' M'}
  {r : Q.RelativePairHom R}

theorem derived_iff (hr : r.IsGeometric) (W : ModuleRep.{u,v,max u v w} P) (n : ℕ)
    (H : ModuleRep.{u,v,z} R) :
    IsDerivedRightAdjointValue (r.comp i) n W H ↔
      IsDerivedRightAdjointValue r n (h.coinduced W) H := by
  let B := ModuleRep.injectiveResolution.{u,v,w} W
  have hi : B.IsInjectiveResolution W := ModuleRep.isInjectiveResolution.{u,v,w} W
  let J := h.coinducedComplex B
  have hj : B.IsRightAdjointComplex i J := h.isRightAdjointComplex B
  obtain ⟨A,ha⟩ := ModuleCochainComplex.exists_rightAdjointComplex.{u,v,u,v,w} hr J
  have hz := coinductionZeroCohomology _ _ _ _ B J (h.isRightAdjointValue W) hi hj
  have he := fun m => h.exact B m (hi.2.choose_spec.2.2.2 m)
  obtain ⟨h₁,h₂⟩ := coinductionDegreeZero _ _ _ _ _ _ _ _ _ i r
    W (h.coinduced W) _ B J A n hi hj he hz ha (A.isCohomology n)
  exact ⟨fun ht => h₁.of_equivalent (h₂.equivalent ht),fun ht => h₂.of_equivalent (h₁.equivalent ht)⟩

end Langlands.Archimedean.HarishChandraPair.Hyperplane
