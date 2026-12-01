import Langlands.Representation.Exponents.GeometricLemmaExponentTransfer
import Langlands.Representation.Exponents.CasselmanNecessity
import Langlands.Representation.Exponents.LeviJacquetCuspidalReduction
import Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityProof
import Langlands.Representation.Geometric.RepresentedGeometricLemmaProof
import Langlands.GroupScheme.Rational.SemistandardProperLeviRankProof
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Rational.ParabolicLeviIntersectionReduction
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Strict exponent bounds for induced square-integrable representations along
nonconjugate Levis -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

section RankIso

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G G' : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]

/-- The relative rank of a torus does not change under an isomorphism of the ambient
group scheme. -/
theorem relativeRootRank_comp_iso_eq (i : T.toGrp ⟶ G) (e : G ≅ G') :
    relativeRootRank (i ≫ e.hom) = relativeRootRank i := by
  have : IsIso e.hom.hom.hom := (Grp.forget _).map_isIso e.hom
  have : IsIso e.inv.hom.hom := (Grp.forget _).map_isIso e.inv
  have h : relativeRoots (i ≫ e.hom) = relativeRoots i := by
    rw [relativeRoots_eq_roots, relativeRoots_eq_roots]
    apply le_antisymm
    · have h := roots_subset_comp e.inv (i ≫ e.hom)
      rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    · exact roots_subset_comp e.hom i
  unfold relativeRootRank relativeRootSpan
  rw [h]

end RankIso

section FullLevi

variable {k : Type u} [Field k]

/-- A closed subgroup with full functorial range is an isomorphism. -/
theorem isIso_of_isClosedSubgroup_of_range_eq_top {G P : GroupScheme (Spec (CommRingCat.of k))}
    (p : P ⟶ G) (hp : IsClosedSubgroup p) (h : SubgroupFunctor.range p = ⊤) : IsIso p := by
  let : IsClosedImmersion p.hom.hom.left := hp
  have hrep : (⊤ : SubgroupFunctor G).IsRepresentedBy p :=
    ⟨Over.mono_of_mono_left _, h⟩
  have hid : (⊤ : SubgroupFunctor G).IsRepresentedBy (𝟙 G) := by
    refine ⟨inferInstance, ?_⟩
    apply SubgroupFunctor.ext
    intro Q
    apply Subgroup.ext
    intro x
    exact ⟨fun _ => trivial, fun _ => ⟨x, Category.comp_id x⟩⟩
  let e := hrep.isoOfIsRepresentedBy hid
  have he : e.hom = p := by
    simpa using hrep.isoOfIsRepresentedBy_hom_comp hid
  rw [← he]
  infer_instance

/-- Let `Q' = L' U'` be a rational parabolic of a connected reductive group `L`, and let
`t : T → L'` be a torus whose composite into `L` is a maximal split torus of `L`. If the
relative rank of `L` is at most that of `L'`, both measured at `t`, then `L' = L`. -/
theorem isIso_levi_comp_parabolic_of_relativeRootRank_le
    {L Q' L' : GroupScheme (Spec (CommRingCat.of k))} (hL : IsConnectedReductive L)
    {q' : Q' ⟶ L} (hq' : IsParabolicSubgroup q') {lQ' : L' ⟶ Q'}
    (hlQ' : IsRationalLeviSubgroup lQ')
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ L')
    (ht : IsMaximalSplitTorus (t ≫ lQ' ≫ q'))
    (hrank : haveI := hL.isAffineHom; haveI := hlQ'.isConnectedReductive.isAffineHom;
      relativeRootRank (t ≫ lQ' ≫ q') ≤ relativeRootRank t) :
    IsIso (lQ' ≫ q') := by
  let := hL.isAffineHom
  let := hlQ'.isConnectedReductive.isAffineHom
  obtain ⟨ψ, hψP, hψM⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical hL hq' hlQ'
  have hcomm : ∀ (X : Over (Spec (CommRingCat.of k)))
      (x : X ⟶ (Gm (Spec (CommRingCat.of k))).X) (y : X ⟶ T.X),
      Commute (x ≫ ψ.hom.hom) (y ≫ (t ≫ lQ' ≫ q').hom.hom) := by
    intro X x y
    have hy : y ≫ (t ≫ lQ' ≫ q').hom.hom ∈ (Dynamic.centralizer ψ).carrier X := by
      rw [← hψM]
      exact SubgroupFunctor.mem_range.mpr ⟨y ≫ t.hom.hom, by
        simp only [Grp.comp_hom_hom, Category.assoc]⟩
    rw [← torusCentralizer_gm_eq_dynamicCentralizer] at hy
    simpa only [Category.id_comp] using (hy X (𝟙 X) x).symm
  obtain ⟨ζ, hζ⟩ := ht.exists_factor_of_commute isSplitTorus_gm ψ hcomm
  let idx := SemistandardSpectralIndex.ofCocharacter (i := t ≫ lQ' ≫ q') hL
    (Additive.ofMul ζ)
  have hP : idx.parabolic = SubgroupFunctor.range q' := by
    change Dynamic.parabolic (ζ ≫ t ≫ lQ' ≫ q') = _
    rw [hζ, hψP]
  have hM : idx.levi = SubgroupFunctor.range (lQ' ≫ q') := by
    change Dynamic.centralizer (ζ ≫ t ≫ lQ' ≫ q') = _
    rw [hζ, hψM]
  have hjc : IsClosedSubgroup (lQ' ≫ q') := hlQ'.isClosedSubgroup.comp hq'.isClosedSubgroup
  have hj : idx.levi.IsRepresentedBy (lQ' ≫ q') :=
    ⟨IsClosedSubgroup.mono_overHom hjc, hM.symm⟩
  have htop : idx.parabolic = ⊤ := by
    by_contra hne
    have hlt := semistandardProperLeviRank k L hL T (t ≫ lQ' ≫ q') ht idx hne L'
      (lQ' ≫ q') hj hjc hlQ'.isConnectedReductive
    have heq : semistandardLeviSplitTorus idx hj = t :=
      SubgroupFunctor.IsRepresentedBy.hom_ext hj (semistandardLeviSplitTorus_comp idx hj)
    rw [heq] at hlt
    omega
  rw [hP] at htop
  have : IsIso q' := isIso_of_isClosedSubgroup_of_range_eq_top q' hq'.isClosedSubgroup htop
  have : IsIso lQ' := hlQ'.isIso_of_isIso_parabolic (p := q') hL
  infer_instance

end FullLevi

section DynamicTransport

variable {S : Scheme.{u}} {H G G' : GroupScheme S}

/-- An isomorphism has full functorial range. -/
private theorem range_eq_top_of_iso (e : G ≅ G') : SubgroupFunctor.range e.hom = ⊤ := by
  apply SubgroupFunctor.ext
  intro T
  apply top_unique
  intro x _
  refine ⟨x ≫ e.inv.hom.hom, ?_⟩
  change (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x
  rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

/-- If `j` has the dynamic centralizer of `λ` as range, then `j ≫ e` has the dynamic
centralizer of `λ ≫ e` as range, for an isomorphism `e`. -/
private theorem range_comp_iso_eq_centralizer {j : H ⟶ G} {lam : (Gm S).toGrp ⟶ G}
    (h : SubgroupFunctor.range j = Dynamic.centralizer lam) (e : G ≅ G') :
    SubgroupFunctor.range (j ≫ e.hom) = Dynamic.centralizer (lam ≫ e.hom) := by
  rw [RepresentedParabolicLeviIntersection.range_comp_eq_map, h,
    Dynamic.centralizer_eq_comap_of_iso lam e, SubgroupFunctor.map_comap,
    range_eq_top_of_iso]
  exact SubgroupFunctor.ext fun _ => Subgroup.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- If `j` has the dynamic contracting subgroup of `λ` as range, then `j ≫ e` has that of
`λ ≫ e` as range, for an isomorphism `e`. -/
private theorem range_comp_iso_eq_unipotent {j : H ⟶ G} {lam : (Gm S).toGrp ⟶ G}
    (h : SubgroupFunctor.range j = Dynamic.unipotent lam) (e : G ≅ G') :
    SubgroupFunctor.range (j ≫ e.hom) = Dynamic.unipotent (lam ≫ e.hom) := by
  rw [RepresentedParabolicLeviIntersection.range_comp_eq_map, h,
    Dynamic.unipotent_eq_comap_of_iso lam e, SubgroupFunctor.map_comap,
    range_eq_top_of_iso]
  exact SubgroupFunctor.ext fun _ => Subgroup.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

end DynamicTransport

end Langlands.GroupScheme

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

namespace GeometricLemmaIntersectionDatum

section DynamicPieces

variable {k : Type u} [Field k] [TopologicalSpace k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)}
  {q : Q ⟶ G} {lQ : L ⟶ Q} {rQ : U ⟶ Q} {hq : IsParabolicSubgroup q}
  {hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ} {hlQ : IsRationalLeviSubgroup lQ}
  {hmulQ : IsIso (subgroupMultiplication lQ rQ)} {z : rationalPoints G}
  (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ z)

/-- If the Levi `L` of `Q` is the dynamic centralizer of `λ`, and `ξ` is a cocharacter of
`M` whose image in `G` is `zλz⁻¹`, then the Levi `M' = M ∩ zLz⁻¹` of `D` is the dynamic
centralizer of `ξ` in `M`. -/
theorem range_levi_eq_centralizer {lam : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (hlam : SubgroupFunctor.range (lQ ≫ q) = Dynamic.centralizer lam)
    {ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M}
    (hξ : ξ ≫ l ≫ p = lam ≫ (G.innerIso z).hom) :
    SubgroupFunctor.range (D.l' ≫ D.p') = Dynamic.centralizer ξ := by
  have hj : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hp.isClosedSubgroup
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hj
  have : Mono (l ≫ p).hom.hom := Over.mono_of_mono_left _
  have hmap : (SubgroupFunctor.range (D.l' ≫ D.p')).map (l ≫ p) =
      (Dynamic.centralizer ξ).map (l ≫ p) := by
    rw [← RepresentedParabolicLeviIntersection.range_comp_eq_map, Category.assoc, D.levi_eq,
      ← Dynamic.range_inf_centralizer ξ (l ≫ p) hj, hξ, ← Category.assoc lQ q,
      range_comp_iso_eq_centralizer hlam]
  rw [← SubgroupFunctor.comap_map_of_mono (l ≫ p) (SubgroupFunctor.range (D.l' ≫ D.p')), hmap,
    SubgroupFunctor.comap_map_of_mono]

/-- If the radical `U` of `Q` is the dynamic contracting subgroup of `λ`, and `ξ` is a
cocharacter of `M` whose image in `G` is `zλz⁻¹`, then the radical `N' = M ∩ zUz⁻¹` of `D`
is the dynamic contracting subgroup of `ξ` in `M`. -/
theorem range_radical_eq_unipotent {lam : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (hlam : SubgroupFunctor.range (rQ ≫ q) = Dynamic.unipotent lam)
    {ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M}
    (hξ : ξ ≫ l ≫ p = lam ≫ (G.innerIso z).hom) :
    SubgroupFunctor.range (D.r' ≫ D.p') = Dynamic.unipotent ξ := by
  have hj : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hp.isClosedSubgroup
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hj
  have : Mono (l ≫ p).hom.hom := Over.mono_of_mono_left _
  have hmap : (SubgroupFunctor.range (D.r' ≫ D.p')).map (l ≫ p) =
      (Dynamic.unipotent ξ).map (l ≫ p) := by
    rw [← RepresentedParabolicLeviIntersection.range_comp_eq_map, Category.assoc, D.radical_eq,
      ← Dynamic.range_inf_unipotent ξ (l ≫ p) hj, hξ, ← Category.assoc rQ q,
      range_comp_iso_eq_unipotent hlam]
  rw [← SubgroupFunctor.comap_map_of_mono (l ≫ p) (SubgroupFunctor.range (D.r' ≫ D.p')), hmap,
    SubgroupFunctor.comap_map_of_mono]

/-- The functorial range of `f ≫ j`, for an isomorphism `f`, is the range of `j`. -/
private theorem range_isIso_comp {S : Scheme.{u}} {H G K : GroupScheme S}
    (f : H ⟶ G) [IsIso f] (j : G ⟶ K) :
    SubgroupFunctor.range (f ≫ j) = SubgroupFunctor.range j := by
  apply SubgroupFunctor.ext
  intro T
  apply Subgroup.ext
  intro x
  rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y ≫ f.hom.hom, by rw [Grp.comp_hom_hom, Category.assoc]⟩
  · rintro ⟨y, rfl⟩
    refine ⟨y ≫ (inv f).hom.hom, ?_⟩
    rw [Grp.comp_hom_hom, Category.assoc, ← Category.assoc (inv f).hom.hom,
      ← Grp.comp_hom_hom, IsIso.inv_hom_id, Grp.id_hom_hom, Category.id_comp]

omit [TopologicalSpace k] in
/-- The rational points of `j ≫ Int(g)` are the conjugate by `g` of those of `j`. -/
private theorem pointImage_comp_innerIso {H : GroupScheme (Spec (CommRingCat.of k))}
    (j : H ⟶ G) (g : rationalPoints G) :
    pointImage (j ≫ (G.innerIso g).hom) = (pointImage j).map (MulAut.conj g).toMonoidHom := by
  have h : rationalPoints.map (j ≫ (G.innerIso g).hom) =
      (rationalPoints.map (G.innerIso g).hom).comp (rationalPoints.map j) :=
    MonoidHom.ext fun y => pointMap_comp_apply j (G.innerIso g).hom y
  rw [pointImage, h, MonoidHom.range_comp, rationalPoints_map_innerIso]

/-- If the inclusion `M' ⟶ M` of the Levi of `D` is an isomorphism and the relative rank of
`L` is at most that of `M`, then `M(k)` is conjugate to `L(k)` in `G(k)`: the Levi `L'` of
`Q'` is then all of `L`, and conjugation by `z` carries `L' = L` onto `M' = M`. -/
theorem exists_conj_eq_of_isIso_levi [IsAffineHom G.X.hom] (hiso : IsIso (D.l' ≫ D.p'))
    {TM TL : CommGroupScheme (Spec (CommRingCat.of k))} (tM : TM.toGrp ⟶ M) (tL : TL.toGrp ⟶ L)
    (htM : IsMaximalSplitTorus (tM ≫ l ≫ p)) (htL : IsMaximalSplitTorus (tL ≫ lQ ≫ q))
    (hrank : haveI := hl.isConnectedReductive.isAffineHom
      haveI := hlQ.isConnectedReductive.isAffineHom
      relativeRootRank tL ≤ relativeRootRank tM) :
    (pointImage (l ≫ p)).map (MulAut.conj z⁻¹).toMonoidHom = pointImage (lQ ≫ q) := by
  have hM := hl.isConnectedReductive
  have hL := hlQ.isConnectedReductive
  have := hM.isAffineHom
  have := hL.isAffineHom
  have := D.hl'.isConnectedReductive.isAffineHom
  have := D.hlQ'.isConnectedReductive.isAffineHom
  have hj : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hp.isClosedSubgroup
  have hjQ : IsClosedSubgroup (lQ ≫ q) := hlQ.isClosedSubgroup.comp hq.isClosedSubgroup
  -- ranks of `M` and of `L`, measured at the torus of `D`
  have htM' : IsMaximalSplitTorus (D.t ≫ D.l' ≫ D.p') :=
    IsMaximalSplitTorus.of_comp hj (by simpa only [Category.assoc] using D.isMaximalSplitTorus)
  have htL' : IsMaximalSplitTorus (D.leviTorus ≫ D.lQ' ≫ D.q') :=
    IsMaximalSplitTorus.of_comp hjQ
      (by simpa only [Category.assoc] using D.isMaximalSplitTorus_leviTorus_comp)
  have hrM : relativeRootRank tM = relativeRootRank D.leviTorus := by
    rw [relativeRootRank_eq_of_maximalSplitTori hM tM (D.t ≫ D.l' ≫ D.p') (htM.of_comp hj) htM']
    have h1 := relativeRootRank_comp_iso_eq D.t (asIso (D.l' ≫ D.p'))
    have h2 := relativeRootRank_comp_iso_eq D.t D.φ.symm
    rw [asIso_hom] at h1
    rw [Iso.symm_hom] at h2
    rw [h1, leviTorus, h2]
  have hrL : relativeRootRank tL = relativeRootRank (D.leviTorus ≫ D.lQ' ≫ D.q') :=
    relativeRootRank_eq_of_maximalSplitTori hL tL _ (htL.of_comp hjQ) htL'
  have hisoQ : IsIso (D.lQ' ≫ D.q') :=
    isIso_levi_comp_parabolic_of_relativeRootRank_le hL D.hq' D.hlQ' D.leviTorus htL'
      (by rw [← hrL, ← hrM]; exact hrank)
  -- the Levi `M` is the conjugate of `L` by `z`
  have hrange : SubgroupFunctor.range (l ≫ p) =
      SubgroupFunctor.range ((lQ ≫ q) ≫ (G.innerIso z).hom) := by
    have hcomp : (D.φ.hom ≫ D.l' ≫ D.p') ≫ l ≫ p =
        (D.lQ' ≫ D.q') ≫ (lQ ≫ q) ≫ (G.innerIso z).hom := by
      simpa only [Category.assoc] using D.φ_comp
    rw [← range_isIso_comp (D.φ.hom ≫ D.l' ≫ D.p') (l ≫ p), hcomp, range_isIso_comp]
  have hpts : pointImage (l ≫ p) = (pointImage (lQ ≫ q)).map (MulAut.conj z).toMonoidHom := by
    rw [← pointImage_comp_innerIso, pointImage_eq_range_carrier, pointImage_eq_range_carrier,
      hrange]
  rw [hpts, Subgroup.map_map]
  convert Subgroup.map_id (pointImage (lQ ≫ q))
  refine MonoidHom.ext fun x => ?_
  simp [mul_assoc]

end DynamicPieces

section Piece

open Langlands.BruhatTits.DynamicUnipotentContainment

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance nonconjugatePieceAmbientPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)}
  {q : Q ⟶ G} {lQ : L ⟶ Q} {rQ : U ⟶ Q} {hq : IsParabolicSubgroup q}
  {hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ} {hlQ : IsRationalLeviSubgroup lQ}
  {hmulQ : IsIso (subgroupMultiplication lQ rQ)} {z : rationalPoints G}
  (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ z)

/-- **Strict bound on one piece of the geometric lemma.** Let `Q = LU` be the parabolic of a
cocharacter `λ` of `G` (so `L = Z_G(λ)` and `U = U_G(λ)`), and let `λ` factor through a
cocharacter `mu` of a split component `A` of `L`. Suppose that the relative rank of `L` is
at most that of `M`, and that conjugation by `z⁻¹` does not carry `M(k)` onto `L(k)`. Then for
every representation `σ` of `M(k)` square integrable modulo the center, every exponent `χ`
of `A(k)` on the piece `i^L_{Q'} ∘ ι ∘ r^M_{P'}` of `σ` satisfies `|χ(mu(t))| < 1` for every
unit `t` with `t^n → 0`. -/
theorem norm_cocharacterPoints_lt_one_of_piece
    {lam : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (hlamL : SubgroupFunctor.range (lQ ≫ q) = Dynamic.centralizer lam)
    (hlamU : SubgroupFunctor.range (rQ ≫ q) = Dynamic.unipotent lam)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ L} (ha : IsSplitComponent a)
    (mu : cocharacterLattice A) (hmu : CommGroupScheme.groupHom mu ≫ a ≫ lQ ≫ q = lam)
    {TM TL : CommGroupScheme (Spec (CommRingCat.of k))} (tM : TM.toGrp ⟶ M) (tL : TL.toGrp ⟶ L)
    (htM : IsMaximalSplitTorus (tM ≫ l ≫ p)) (htL : IsMaximalSplitTorus (tL ≫ lQ ≫ q))
    (hrank : haveI := hl.isConnectedReductive.isAffineHom
      haveI := hlQ.isConnectedReductive.isAffineHom
      relativeRootRank tL ≤ relativeRootRank tM)
    (hnc : (pointImage (l ≫ p)).map (MulAut.conj z⁻¹).toMonoidHom ≠ pointImage (lQ ≫ q)) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ [MeasurableSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      [BorelSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      (haar : MeasureTheory.Measure (rationalPoints M ⧸ Subgroup.center (rationalPoints M)))
      [haar.IsHaarMeasure] (σ : SmoothRep.{0, u, v} ℂ (rationalPoints M)),
      IsSquareIntegrableModCenter σ.representation haar →
      ∀ χ : rationalPoints A.toGrp →* ℂˣ,
        IsGeneralizedEigencharacter ((D.pieceFunctor.obj σ).ρ.comp (rationalPoints.map a)) χ →
        ∀ t : kˣ, Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0) →
          ‖(χ (CocharacterUniformizer.cocharacterPoints k A mu t) : ℂ)‖ < 1 := by
  have hM := hl.isConnectedReductive
  have := hM.isAffineHom
  have := hM.smooth
  have := hM.connectedSpace
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro _ _ haar _ σ hσ χ hχ t ht
  obtain ⟨A', a', f, ha', hf⟩ := D.exists_isSplitComponent_factor ha
  have hJ : letI := leviPointTopology D.l' D.hl'
      ((leviJacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj σ).IsAdmissible := by
    let := leviPointTopology D.l' D.hl'
    exact isAdmissible_comp_continuousMulEquiv _ (leviPointsEquiv D.p' D.l' D.hp' D.hl')
      (arbitraryParabolicJacquetAdmissibility k M hM D.P' D.M' D.N' D.p' D.l' D.r' D.hp' D.hl'
        D.hr' D.hmul' σ hσ.1)
  obtain ⟨ψ, hψ, hψχ⟩ := D.exists_isNormalizedJacquetExponent_of_piece ha ha'
    (Additive.ofMul f) hf σ hJ χ hχ
  -- the cocharacter `ξ` of `M` lying over `zλz⁻¹`, through the torus of `D`
  obtain ⟨g, hg⟩ := D.exists_factor_leviTorus ha'.1
  have hgt : a' ≫ D.φ.hom = g ≫ D.t := by
    rw [← hg, leviTorus, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let tM' : D.torus.toGrp ⟶ M := D.t ≫ D.l' ≫ D.p'
  let ζ : cocharacterLattice D.torus := Additive.ofMul (CommGroupScheme.groupHom mu ≫ f ≫ g)
  let ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M := CommGroupScheme.groupHom ζ ≫ tM'
  have hξa : ξ = CommGroupScheme.groupHom mu ≫ f ≫ a' ≫ D.φ.hom ≫ D.l' ≫ D.p' := by
    rw [← Category.assoc a', hgt]
    show (CommGroupScheme.groupHom mu ≫ f ≫ g) ≫ D.t ≫ D.l' ≫ D.p' = _
    simp only [Category.assoc]
  have hφ : D.φ.hom ≫ D.l' ≫ D.p' ≫ l ≫ p =
      D.lQ' ≫ D.q' ≫ lQ ≫ q ≫ (G.innerIso z).hom := by
    simpa only [Category.assoc] using D.φ_comp
  have hξ : ξ ≫ l ≫ p = lam ≫ (G.innerIso z).hom := by
    rw [hξa, ← hmu, ← hf]
    simp only [Category.assoc, hφ]
  have hj : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hp.isClosedSubgroup
  have htM' : IsMaximalSplitTorus tM' :=
    IsMaximalSplitTorus.of_comp hj
      (by simpa only [tM', Category.assoc] using D.isMaximalSplitTorus)
  by_cases hzero : ∀ α ∈ relativeRoots tM', latticePairing D.torus α ζ = 0
  · -- `ξ` is central: then `M' = M`, and `M` is conjugate to `L`
    exfalso
    have hcen : IsCentral ξ :=
      rootAnnihilatorCentrality k M D.torus htM'.isSplitSubtorus.1 tM' ζ hzero
    have htop : SubgroupFunctor.range (D.l' ≫ D.p') = ⊤ := by
      rw [D.range_levi_eq_centralizer hlamL hξ]
      exact (isCentral_iff_dynamicCentralizer_eq_top _).mp hcen
    have hiso : IsIso (D.l' ≫ D.p') := isIso_of_isClosedSubgroup_of_range_eq_top (D.l' ≫ D.p')
      (D.hl'.isClosedSubgroup.comp D.hp'.isClosedSubgroup) htop
    exact hnc (D.exists_conj_eq_of_isIso_levi hiso tM tL htM htL hrank)
  · -- a relative root of `M` pairing positively with `ξ`
    push Not at hzero
    obtain ⟨α₀, hα₀, hne⟩ := hzero
    obtain ⟨α, hα, hpos⟩ : ∃ α ∈ relativeRoots tM', 0 < latticePairing D.torus α ζ := by
      rcases lt_or_gt_of_ne hne with hn | hp'
      · refine ⟨-α₀, relativeRootNegation k M hM D.torus tM' htM' α₀ hα₀, ?_⟩
        rw [map_neg, LinearMap.neg_apply]
        omega
      · exact ⟨α₀, hα₀, hp'⟩
    obtain ⟨x, hx, hx1⟩ := RelativeRoot.exists_rootPoint_actual htM'.isSplitSubtorus.1 tM' hα
    have hxU : x ∈ (Dynamic.unipotent ξ).carrier (Over.mk (𝟙 _)) :=
      RelativeRoot.subgroup_le_dynamicUnipotent tM' ζ hpos _ hx
    have eN : pointImage (D.r' ≫ D.p') = (Dynamic.unipotent ξ).carrier (Over.mk (𝟙 _)) := by
      rw [pointImage_eq_range_carrier, D.range_radical_eq_unipotent hlamU hξ]
    have eL : pointImage (D.l' ≫ D.p') = (Dynamic.centralizer ξ).carrier (Over.mk (𝟙 _)) := by
      rw [pointImage_eq_range_carrier, D.range_levi_eq_centralizer hlamL hξ]
    have hχB := (isNormalizedJacquetExponent_iff D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul'
      (ha'.comp_iso D.φ) σ ψ).mp hψ
    let mu' : cocharacterLattice A' := Additive.ofMul (CommGroupScheme.groupHom mu ≫ f)
    let a0 := CocharacterUniformizer.cocharacterPoints k A' mu' t
    have ha0 : ((splitComponentPointsMap (D.l' ≫ D.p') (a' ≫ D.φ.hom) a0 :
        pointImage (D.l' ≫ D.p')) : rationalPoints M) = cocharPoint ξ t := by
      rw [splitComponentPointsMap_cocharacterPoints, hξa]
      show cocharPoint ((CommGroupScheme.groupHom mu ≫ f) ≫ (a' ≫ D.φ.hom) ≫ D.l' ≫ D.p') t = _
      simp only [Category.assoc]
    have hlt := norm_lt_one_of_squareIntegrable_dynamic_of_eq haar hM ξ ξ
      (fun y hy => Dynamic.unipotent_le_parabolic _ _ hy)
      (fun y hy => Dynamic.unipotent_le_parabolic _ _ hy) x hx1 hxU hxU σ hσ
      (pointImage (D.r' ≫ D.p')) (pointImage (D.l' ≫ D.p')) _ _ eN eL
      (splitComponentPointsMap (D.l' ≫ D.p') (a' ≫ D.φ.hom))
      (splitComponentPointsMap_mem_center (D.l' ≫ D.p') (ha'.comp_iso D.φ)) ψ hχB a0 a0 t ht
      ha0 ha0
    have hval : χ (CocharacterUniformizer.cocharacterPoints k A mu t) = ψ a0 := by
      rw [← hψχ, MonoidHom.comp_apply]
      congr 1
    rw [hval]
    exact hlt

end Piece

end GeometricLemmaIntersectionDatum

section Glued

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance nonconjugateGluedAmbientPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)}
  {q : Q ⟶ G} {lQ : L ⟶ Q} {rQ : U ⟶ Q} {hq : IsParabolicSubgroup q}
  {hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ} {hlQ : IsRationalLeviSubgroup lQ}
  {hmulQ : IsIso (subgroupMultiplication lQ rQ)}

/-- **Strict bound for `r_Q ∘ i_P` along a nonconjugate Levi.** Let `Q = LU` be the
parabolic of a cocharacter `λ` of `G`, with `λ` factoring through a cocharacter `mu` of a
split component `A` of `L`. Suppose that the relative rank of `L` is at most that of `M`
and that no element of `G(k)` conjugates `M(k)` onto `L(k)`. If `r_Q ∘ i_P` is glued from
the pieces of intersection data `D i`, then for every representation `σ` of `M(k)` square
integrable modulo the center, every exponent `χ` of `A(k)` on `r_Q i_P σ` satisfies
`|χ(mu(t))| < 1` for every unit `t` with `t^n → 0`. -/
theorem norm_cocharacterPoints_lt_one_of_isGluedFrom {m : ℕ} {z : Fin m → rationalPoints G}
    (D : ∀ i, GeometricLemmaIntersectionDatum p l r hp hr hl hmul
      q lQ rQ hq hrQ hlQ hmulQ (z i))
    (hD : IsGluedFrom
      (leviJacquetInductionFunctor.{u, v} p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ)
      (fun i => (D i).pieceFunctor))
    {lam : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (hlamL : SubgroupFunctor.range (lQ ≫ q) = Dynamic.centralizer lam)
    (hlamU : SubgroupFunctor.range (rQ ≫ q) = Dynamic.unipotent lam)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ L} (ha : IsSplitComponent a)
    (mu : cocharacterLattice A) (hmu : CommGroupScheme.groupHom mu ≫ a ≫ lQ ≫ q = lam)
    {TM TL : CommGroupScheme (Spec (CommRingCat.of k))} (tM : TM.toGrp ⟶ M) (tL : TL.toGrp ⟶ L)
    (htM : IsMaximalSplitTorus (tM ≫ l ≫ p)) (htL : IsMaximalSplitTorus (tL ≫ lQ ≫ q))
    (hrank : haveI := hl.isConnectedReductive.isAffineHom
      haveI := hlQ.isConnectedReductive.isAffineHom
      relativeRootRank tL ≤ relativeRootRank tM)
    (hnc : ∀ g : rationalPoints G,
      (pointImage (l ≫ p)).map (MulAut.conj g).toMonoidHom ≠ pointImage (lQ ≫ q)) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ [MeasurableSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      [BorelSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      (haar : MeasureTheory.Measure (rationalPoints M ⧸ Subgroup.center (rationalPoints M)))
      [haar.IsHaarMeasure] (σ : SmoothRep.{0, u, v} ℂ (rationalPoints M)),
      IsSquareIntegrableModCenter σ.representation haar →
      ∀ χ : rationalPoints A.toGrp →* ℂˣ,
        IsGeneralizedEigencharacter
          (((leviJacquetInductionFunctor.{u, v} p l r hp hr hl hmul q lQ rQ hq hrQ hlQ
            hmulQ).obj σ).ρ.comp (rationalPoints.map a)) χ →
        ∀ t : kˣ, Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0) →
          ‖(χ (CocharacterUniformizer.cocharacterPoints k A mu t) : ℂ)‖ < 1 := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro _ _ haar _ σ hσ χ hχ t ht
  obtain ⟨i, hi⟩ := hD.exists_isGeneralizedEigencharacter σ (rationalPoints.map a) χ hχ
  exact (D i).norm_cocharacterPoints_lt_one_of_piece hlamL hlamU ha mu hmu tM tL htM htL hrank
    (hnc (z i)⁻¹) haar σ hσ χ hi t ht

end Glued

end Langlands.Aubert.General.RepresentedParabolic
